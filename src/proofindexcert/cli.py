"""Command-line interface for ProofIndexCert (`proofindexcert`)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

from proofindexcert.channel1_audit import run_channel1_audit
from proofindexcert.ir import DeclNode, DepPin, ProofIndexCertError, ThmExpr, hex_to_u64
from proofindexcert.shim import (
    canonical_theorem_hash,
    find_duplicate_theorems,
    verify_repo_translation_dag,
)
from proofindexcert.verify import verify_golden_vectors_3way


def _load_json(path: str) -> Any:
    return json.loads(Path(path).read_text(encoding="utf-8"))


def _cmd_hash(args: argparse.Namespace) -> int:
    data = _load_json(args.input)
    expr = ThmExpr.from_dict(data)
    h_hex, canon = canonical_theorem_hash(expr, require_closed=not args.allow_open)
    print(json.dumps({"canonical_hash": h_hex, "canonical_expr": canon.to_dict()}, indent=2))
    return 0


def _cmd_dedup(args: argparse.Namespace) -> int:
    raw = _load_json(args.input)
    if not isinstance(raw, dict):
        raise ProofIndexCertError("dedup input JSON must map theorem names to ThmExpr objects")
    theorems = {str(k): ThmExpr.from_dict(v) for k, v in raw.items()}
    rep = find_duplicate_theorems(theorems)
    payload = {
        "total_theorems": rep.total_theorems,
        "unique_canonical": rep.unique_canonical,
        "bucket_digest": rep.bucket_digest,
        "duplicate_clusters": [
            {"canon_hash": h, "members": list(m)} for h, m in rep.duplicate_clusters
        ],
    }
    print(json.dumps(payload, indent=2))
    if args.fail_on_duplicates and rep.duplicate_clusters:
        return 1
    return 0


def _cmd_verify_dag(args: argparse.Namespace) -> int:
    raw = _load_json(args.input)
    if not isinstance(raw, list):
        raise ProofIndexCertError("verify-dag input JSON must be a list of DeclNode objects")
    nodes: list[DeclNode] = []
    for item in raw:
        deps = tuple(DepPin.from_dict(p) for p in item.get("deps", []))
        nodes.append(
            DeclNode(
                id=int(item["id"]),
                status=item["status"],
                deps=deps,
                src_hash=hex_to_u64(item["src_hash"]),
                dst_hash=hex_to_u64(item["dst_hash"]),
                compiled_ok=bool(item["compiled_ok"]),
                sorry_count=int(item["sorry_count"]),
                name=str(item.get("name", "")),
            )
        )
    rep = verify_repo_translation_dag(nodes, fail_closed=False)
    print(
        json.dumps(
            {
                "passed": rep.passed,
                "is_acyclic": rep.is_acyclic,
                "all_upstreams_frozen_matched": rep.all_upstreams_frozen_matched,
                "all_compiled_clean": rep.all_compiled_clean,
                "all_semantically_aligned": rep.all_semantically_aligned,
                "repo_merkle_digest": rep.repo_merkle_digest,
                "violations": list(rep.violations),
            },
            indent=2,
        )
    )
    return 0 if rep.passed else 1


def _cmd_verify_golden(args: argparse.Namespace) -> int:
    gpath = Path(args.golden) if args.golden else None
    rep = verify_golden_vectors_3way(gpath, require_native=args.require_native)
    print(
        json.dumps(
            {
                "passed": rep.passed,
                "sha256_verified": rep.sha256_verified,
                "native_loaded": rep.native_loaded,
                "avx512_active": rep.avx512_active,
                "pair_cases_checked": rep.pair_cases_checked,
                "dag_nodes_checked": rep.dag_nodes_checked,
                "golden_sha256": rep.golden_sha256,
                "mismatches": list(rep.mismatches),
            },
            indent=2,
        )
    )
    return 0 if rep.passed else 1


def _cmd_audit_channel1(args: argparse.Namespace) -> int:
    res = run_channel1_audit(
        repos_root=Path(args.repos_root) if args.repos_root else None,
        mathlib_dir=Path(args.mathlib_dir) if args.mathlib_dir else None,
        hippo_index_dir=Path(args.hippo_dir) if args.hippo_dir else None,
    )
    print(json.dumps(res, indent=2))
    return 0 if res["zero_sibling_writes"] else 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="proofindexcert",
        description="ProofIndexCert v1.0.0: Certified Theorem Hashing, Smtlink-3 & Repo DAG CLI",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_hash = sub.add_parser("hash", help="Compute canonical PI1 theorem hash of a ThmExpr JSON")
    p_hash.add_argument("input", help="Path to ThmExpr JSON file")
    p_hash.add_argument("--allow-open", action="store_true", help="Allow open De Bruijn terms")
    p_hash.set_defaults(func=_cmd_hash)

    p_dedup = sub.add_parser("dedup", help="Detect modulo-rewrite duplicate theorems in JSON map")
    p_dedup.add_argument("input", help="Path to JSON map {name: ThmExpr}")
    p_dedup.add_argument(
        "--fail-on-duplicates", action="store_true", help="Exit 1 if duplicates exist"
    )
    p_dedup.set_defaults(func=_cmd_dedup)

    p_dag = sub.add_parser("verify-dag", help="Verify FormalWeaver repository translation DAG JSON")
    p_dag.add_argument("input", help="Path to JSON list of DeclNode objects")
    p_dag.set_defaults(func=_cmd_verify_dag)

    p_gv = sub.add_parser(
        "verify-golden", help="Run 3-way Lean <-> Python <-> AVX-512 parity check"
    )
    p_gv.add_argument("--golden", default=None, help="Path to golden_vectors.json")
    p_gv.add_argument(
        "--require-native", action="store_true", help="Fail if native AVX-512 DLL is not loaded"
    )
    p_gv.set_defaults(func=_cmd_verify_golden)

    p_ch1 = sub.add_parser("audit-channel1", help="Run strictly read-only Channel-1 local audit")
    p_ch1.add_argument("--repos-root", default=None)
    p_ch1.add_argument("--mathlib-dir", default=None)
    p_ch1.add_argument("--hippo-dir", default=None)
    p_ch1.set_defaults(func=_cmd_audit_channel1)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return int(args.func(args))
    except ProofIndexCertError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
