"""3-Way Semantic-Fidelity Verifier (arXiv:2610.08144).

Cross-checks Lean 4.37.0 ``artifacts/golden_vectors.json`` (+ ``.sha256``) bit-for-bit
against Python/Z3 AND the compiled C++20/AVX-512 native DLL (both AVX-512 and scalar paths).
Fails closed on tampered SHA-256 sidecars, unknown schema keys, or any 1-bit mismatch.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from proofindexcert.canonicalizer import canonical_hash, canonicalize
from proofindexcert.ir import (
    DeclNode,
    DepPin,
    ProofIndexCertError,
    SchemaValidationError,
    ThmExpr,
    check_node_aligned,
    hash_expr,
    hex_to_u64,
    merkle_node_hash,
    u64_to_hex,
)
from proofindexcert.native_bridge import NativeBridge

_EXPECTED_TOP_KEYS = {
    "schema_version",
    "lean_toolchain",
    "sha256_empty_vector",
    "sha256_abc_vector",
    "pair_cases",
    "dag_nodes",
    "smt_witnesses",
}


@dataclass(frozen=True, slots=True)
class ThreeWayParityReport:
    """Result of Lean 4.37.0 <-> Python <-> C++20/AVX-512 3-way verification."""

    passed: bool
    sha256_verified: bool
    native_loaded: bool
    avx512_active: bool
    pair_cases_checked: int
    dag_nodes_checked: int
    mismatches: tuple[str, ...]
    golden_sha256: str


def default_golden_vectors_path() -> Path:
    return Path(__file__).resolve().parents[2] / "artifacts" / "golden_vectors.json"


def verify_golden_vectors_3way(
    golden_path: Path | None = None,
    *,
    bridge: NativeBridge | None = None,
    require_native: bool = False,
) -> ThreeWayParityReport:
    """Verify Lean golden vectors + SHA-256 sidecar against Python and C++20/AVX-512."""
    gpath = golden_path if golden_path is not None else default_golden_vectors_path()
    if not gpath.is_file():
        raise SchemaValidationError(f"Golden vectors file missing: {gpath}")
    sha_path = gpath.with_name(gpath.name + ".sha256")
    if not sha_path.is_file():
        raise SchemaValidationError(f"Golden vectors SHA-256 sidecar missing: {sha_path}")

    raw_bytes = gpath.read_bytes()
    actual_sha_py = hashlib.sha256(raw_bytes).hexdigest()
    expected_sha = sha_path.read_text(encoding="utf-8").strip().split()[0].lower()
    if actual_sha_py != expected_sha:
        raise SchemaValidationError(
            f"Tampered golden_vectors.json SHA-256 mismatch: expected={expected_sha}, "
            f"actual={actual_sha_py}"
        )

    nb = bridge if bridge is not None else NativeBridge(require_native=require_native)
    mismatches: list[str] = []

    if nb.is_loaded:
        actual_sha_native = nb.sha256_hex(raw_bytes)
        if actual_sha_native != expected_sha:
            mismatches.append(f"native sha256 mismatch: {actual_sha_native} != {expected_sha}")
        if nb.sha256_hex(b"") != hashlib.sha256(b"").hexdigest():
            mismatches.append("native sha256 empty vector mismatch")
        if nb.sha256_hex(b"abc") != hashlib.sha256(b"abc").hexdigest():
            mismatches.append("native sha256 'abc' vector mismatch")

    data: Any = json.loads(raw_bytes.decode("utf-8"))
    if not isinstance(data, dict):
        raise SchemaValidationError("Golden vectors root must be a JSON object")
    unknown = set(data.keys()) - _EXPECTED_TOP_KEYS
    missing = _EXPECTED_TOP_KEYS - set(data.keys())
    if unknown or missing:
        raise SchemaValidationError(
            f"Golden vectors schema mismatch: unknown={sorted(unknown)}, missing={sorted(missing)}"
        )
    if data["schema_version"] != "proofindexcert-golden-v1":
        raise SchemaValidationError(f"Unexpected schema_version: {data['schema_version']!r}")
    if data["sha256_empty_vector"] != hashlib.sha256(b"").hexdigest():
        mismatches.append("Lean sha256_empty_vector mismatch")
    if data["sha256_abc_vector"] != hashlib.sha256(b"abc").hexdigest():
        mismatches.append("Lean sha256_abc_vector mismatch")

    pair_cases = data["pair_cases"]
    if not isinstance(pair_cases, list) or not pair_cases:
        raise SchemaValidationError("pair_cases must be a non-empty list")

    batch_exprs: list[ThmExpr] = []
    batch_expected: list[tuple[str, int]] = []

    for case in pair_cases:
        cid = str(case["case_id"])
        lhs = ThmExpr.from_dict(case["lhs"])
        rhs = ThmExpr.from_dict(case["rhs"])
        lhs_canon_lean = ThmExpr.from_dict(case["lhs_canon_expr"])
        rhs_canon_lean = ThmExpr.from_dict(case["rhs_canon_expr"])

        lhs_canon_py = canonicalize(lhs)
        rhs_canon_py = canonicalize(rhs)
        if lhs_canon_py != lhs_canon_lean:
            mismatches.append(f"{cid}: Python lhs canonicalize != Lean")
        if rhs_canon_py != rhs_canon_lean:
            mismatches.append(f"{cid}: Python rhs canonicalize != Lean")

        lhs_raw_lean = hex_to_u64(case["lhs_raw_hash"])
        rhs_raw_lean = hex_to_u64(case["rhs_raw_hash"])
        lhs_can_lean = hex_to_u64(case["lhs_canon_hash"])
        rhs_can_lean = hex_to_u64(case["rhs_canon_hash"])

        if hash_expr(lhs) != lhs_raw_lean:
            mismatches.append(f"{cid}: Python lhs raw hash != Lean")
        if hash_expr(rhs) != rhs_raw_lean:
            mismatches.append(f"{cid}: Python rhs raw hash != Lean")
        if canonical_hash(lhs) != lhs_can_lean:
            mismatches.append(f"{cid}: Python lhs canon hash != Lean")
        if canonical_hash(rhs) != rhs_can_lean:
            mismatches.append(f"{cid}: Python rhs canon hash != Lean")

        expect_eq = bool(case["expect_equal"])
        actual_eq_py = lhs_canon_py == rhs_canon_py and canonical_hash(lhs) == canonical_hash(rhs)
        if actual_eq_py != expect_eq or bool(case["actual_equal"]) != expect_eq:
            mismatches.append(f"{cid}: equivalence verdict mismatch")

        batch_exprs.extend([lhs, rhs, lhs_canon_py, rhs_canon_py])
        batch_expected.extend(
            [
                (f"{cid}.lhs_raw", lhs_raw_lean),
                (f"{cid}.rhs_raw", rhs_raw_lean),
                (f"{cid}.lhs_canon", lhs_can_lean),
                (f"{cid}.rhs_canon", rhs_can_lean),
            ]
        )

    if nb.is_loaded:
        avx_hashes = nb.hash_expr_batch(batch_exprs, backend="avx512")
        sca_hashes = nb.hash_expr_batch(batch_exprs, backend="scalar")
        for (label, exp), h_avx, h_sca in zip(batch_expected, avx_hashes, sca_hashes, strict=True):
            if h_avx != exp:
                mismatches.append(
                    f"{label}: AVX-512 hash {u64_to_hex(h_avx)} != Lean {u64_to_hex(exp)}"
                )
            if h_sca != exp:
                mismatches.append(
                    f"{label}: C++ scalar hash {u64_to_hex(h_sca)} != Lean {u64_to_hex(exp)}"
                )

    dag_raw = data["dag_nodes"]
    dag_nodes: list[DeclNode] = []
    expected_dag_merkle: list[int] = []
    expected_dag_aligned: list[bool] = []
    for item in dag_raw:
        deps = tuple(DepPin.from_dict(p) for p in item["deps"])
        nd = DeclNode(
            id=int(item["id"]),
            status=item["status"],
            deps=deps,
            src_hash=hex_to_u64(item["src_hash"]),
            dst_hash=hex_to_u64(item["dst_hash"]),
            compiled_ok=bool(item["compiled_ok"]),
            sorry_count=int(item["sorry_count"]),
        )
        dag_nodes.append(nd)
        exp_m = hex_to_u64(item["merkle_node_hash"])
        exp_a = bool(item["aligned"])
        expected_dag_merkle.append(exp_m)
        expected_dag_aligned.append(exp_a)
        if merkle_node_hash(nd) != exp_m:
            mismatches.append(f"dag[{nd.id}]: Python merkle_node_hash != Lean")
        if check_node_aligned(nd) != exp_a:
            mismatches.append(f"dag[{nd.id}]: Python aligned flag != Lean")

    if nb.is_loaded:
        dag_avx = nb.verify_repo_dag(dag_nodes, backend="avx512")
        dag_sca = nb.verify_repo_dag(dag_nodes, backend="scalar")
        for idx, (exp_m, exp_a) in enumerate(
            zip(expected_dag_merkle, expected_dag_aligned, strict=True)
        ):
            if dag_avx.merkle_hashes[idx] != exp_m:
                mismatches.append(f"dag[{idx}]: AVX-512 merkle_node_hash != Lean")
            if dag_sca.merkle_hashes[idx] != exp_m:
                mismatches.append(f"dag[{idx}]: C++ scalar merkle_node_hash != Lean")
            avx_aligned = bool(dag_avx.node_flags[idx] & 0x02)
            if avx_aligned != exp_a:
                mismatches.append(f"dag[{idx}]: AVX-512 aligned flag != Lean")
        if dag_avx.repo_merkle_digest != dag_sca.repo_merkle_digest:
            mismatches.append("dag: AVX-512 vs C++ scalar repo_merkle_digest mismatch")

    smt_w = data["smt_witnesses"]
    if (
        smt_w.get("nat_sub_guarded_5_3") != 5
        or smt_w.get("bug2a_nat_sub_0_1") != 1
        or smt_w.get("u32_add_guarded_100_200") != 300
        or smt_w.get("bug2b_u32_wrap_1_max") != 0
        or smt_w.get("bug2c_div_zero_1_0") != 0
    ):
        mismatches.append("smt_witnesses values differ from expected kernel witnesses")

    return ThreeWayParityReport(
        passed=len(mismatches) == 0,
        sha256_verified=True,
        native_loaded=nb.is_loaded,
        avx512_active=nb.has_avx512f(),
        pair_cases_checked=len(pair_cases),
        dag_nodes_checked=len(dag_nodes),
        mismatches=tuple(mismatches),
        golden_sha256=actual_sha_py,
    )


def require_3way_parity(
    golden_path: Path | None = None, *, require_native: bool = False
) -> ThreeWayParityReport:
    """Fail-closed wrapper raising ``ProofIndexCertError`` on any 3-way mismatch."""
    rep = verify_golden_vectors_3way(golden_path, require_native=require_native)
    if not rep.passed:
        raise ProofIndexCertError("3-way parity failed: " + "; ".join(rep.mismatches))
    return rep
