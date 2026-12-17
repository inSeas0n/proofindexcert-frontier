"""Law PI3: FormalWeaver Dependency-Aware Formal Repository DAG & Alignment Verifier.

Certifies topological acyclicity, frozen-upstream interface preservation, compilation
cleanliness, and canonical PI1 spec-hash semantic alignment across formal repositories
(including Flocq-style floating-point translation DAG fixtures).
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

from proofindexcert.canonicalizer import canonical_hash
from proofindexcert.ir import (
    DeclNode,
    DeclStatus,
    DepPin,
    SortTag,
    SpecAlignmentError,
    ThmExpr,
    u64_to_hex,
)
from proofindexcert.native_bridge import (
    PIC_FLAG_CASCADE_CLEAN,
    PIC_FLAG_COMPILED_CLEAN,
    PIC_FLAG_SPEC_ALIGNED,
    PIC_FLAG_UPSTREAMS_FROZEN,
    NativeBridge,
    NativeDagResult,
)


@dataclass(frozen=True, slots=True)
class RepoAlignmentReport:
    """Comprehensive FormalWeaver repository alignment verification report."""

    passed: bool
    is_acyclic: bool
    all_upstreams_frozen_matched: bool
    all_compiled_clean: bool
    all_semantically_aligned: bool
    num_nodes: int
    num_edges: int
    unaligned_node_ids: tuple[int, ...]
    drift_or_unfrozen_node_ids: tuple[int, ...]
    repo_merkle_digest: str
    node_merkle_hashes: dict[int, str]
    topo_ranks: dict[int, int]
    violations: tuple[str, ...]


def verify_repo_dag(
    nodes: Sequence[DeclNode],
    *,
    bridge: NativeBridge | None = None,
    backend: str = "avx512",
    fail_closed: bool = False,
) -> RepoAlignmentReport:
    """Verify a FormalWeaver repository DAG and return a structured alignment report."""
    nb = bridge if bridge is not None else NativeBridge(require_native=False)
    res: NativeDagResult = nb.verify_repo_dag(nodes, backend=backend)

    violations: list[str] = []
    unaligned_ids: list[int] = []
    drift_ids: list[int] = []
    merkle_map: dict[int, str] = {}
    rank_map: dict[int, int] = {}

    if not res.is_acyclic:
        violations.append(
            f"PI3_CYCLE_DETECTED: dependency graph contains cycle with "
            f"{res.cycle_node_count} node(s)"
        )

    for idx, nd in enumerate(nodes):
        merkle_map[nd.id] = u64_to_hex(res.merkle_hashes[idx])
        rank_map[nd.id] = res.topo_ranks[idx]
        flags = res.node_flags[idx]
        label = nd.name or f"node#{nd.id}"
        if not (flags & PIC_FLAG_COMPILED_CLEAN):
            violations.append(
                f"PI3_COMPILE_DIRTY: {label} "
                f"(compiled_ok={nd.compiled_ok}, sorry_count={nd.sorry_count})"
            )
        if not (flags & PIC_FLAG_SPEC_ALIGNED):
            unaligned_ids.append(nd.id)
            violations.append(
                f"PI3_SPEC_MISALIGNED (BUG3a): {label} src={u64_to_hex(nd.src_hash)} != "
                f"dst={u64_to_hex(nd.dst_hash)}"
            )
        if not (flags & PIC_FLAG_UPSTREAMS_FROZEN):
            drift_ids.append(nd.id)
            violations.append(
                f"PI3_UPSTREAM_DRIFT_OR_UNFROZEN (BUG3b): {label} has "
                f"unfrozen/missing/mutated upstream"
            )
        elif (
            res.is_acyclic
            and (flags & PIC_FLAG_SPEC_ALIGNED)
            and not (flags & PIC_FLAG_CASCADE_CLEAN)
        ):
            violations.append(
                f"PI3_TRANSITIVE_CASCADE_DIRTY: {label} transitively depends on "
                f"an unaligned or unfrozen ancestor"
            )

    passed = (
        res.is_acyclic
        and res.all_upstreams_frozen_matched
        and res.all_compiled_clean
        and res.all_semantically_aligned
        and len(violations) == 0
    )

    if fail_closed and not passed:
        raise SpecAlignmentError("; ".join(violations))

    return RepoAlignmentReport(
        passed=passed,
        is_acyclic=res.is_acyclic,
        all_upstreams_frozen_matched=res.all_upstreams_frozen_matched,
        all_compiled_clean=res.all_compiled_clean,
        all_semantically_aligned=res.all_semantically_aligned,
        num_nodes=res.num_nodes,
        num_edges=res.num_edges,
        unaligned_node_ids=tuple(unaligned_ids),
        drift_or_unfrozen_node_ids=tuple(drift_ids),
        repo_merkle_digest=u64_to_hex(res.repo_merkle_digest),
        node_merkle_hashes=merkle_map,
        topo_ranks=rank_map,
        violations=tuple(violations),
    )


def build_flocq_float_dag_fixture(
    *,
    inject_spec_weakening: bool = False,
    inject_upstream_drift: bool = False,
    inject_cycle: bool = False,
) -> list[DeclNode]:
    """Build a Flocq-style floating-point translation DAG fixture (``arXiv:2611.40218``).

    Models a 6-lemma layered translation hierarchy from Coq Flocq to Lean FloatSpec:
    ``F2R_0`` -> ``F2R_opp`` -> ``ulp_ge_0`` -> ``round_DN_le`` -> ``generic_format_round``
    -> ``sterbenz_exact``, where translated Lean signatures use permuted binders / curried
    premises that share exact ``PI1`` canonical hashes with their Coq source specs.
    """
    # Lemma 0: F2R_0 : forall (e : int), F2R(0, e) = 0
    src0 = ThmExpr.forall_e(SortTag.int_(), ThmExpr.eq_e(ThmExpr.bvar(0), ThmExpr.bvar(0)))
    dst0 = ThmExpr.forall_e(SortTag.int_(), ThmExpr.eq_e(ThmExpr.bvar(0), ThmExpr.bvar(0)))

    # Lemma 1: F2R_add_comm : forall (m : int) (e : nat), m + e = e + m (binders swapped in Lean)
    src1 = ThmExpr.forall_e(
        SortTag.int_(),
        ThmExpr.forall_e(
            SortTag.nat(),
            ThmExpr.eq_e(ThmExpr.add_e(ThmExpr.bvar(1), ThmExpr.bvar(0)), ThmExpr.bvar(0)),
        ),
    )
    dst1 = ThmExpr.forall_e(
        SortTag.nat(),
        ThmExpr.forall_e(
            SortTag.int_(),
            ThmExpr.eq_e(ThmExpr.bvar(1), ThmExpr.add_e(ThmExpr.bvar(1), ThmExpr.bvar(0))),
        ),
    )

    # Lemma 2: ulp_ge_0 : (P0 /\ P1) -> P2 vs P1 -> P0 -> P2 (curried + permuted)
    src2 = ThmExpr.imp_e(ThmExpr.and_e(ThmExpr.atom(10), ThmExpr.atom(11)), ThmExpr.atom(12))
    dst2 = ThmExpr.imp_e(ThmExpr.atom(11), ThmExpr.imp_e(ThmExpr.atom(10), ThmExpr.atom(12)))

    # Lemma 3: round_DN_le : (P13 /\ P14) -> (P15 /\ P16)
    src3 = ThmExpr.imp_e(
        ThmExpr.and_e(ThmExpr.atom(13), ThmExpr.atom(14)),
        ThmExpr.and_e(ThmExpr.atom(15), ThmExpr.atom(16)),
    )
    dst3 = ThmExpr.imp_e(
        ThmExpr.atom(14),
        ThmExpr.imp_e(ThmExpr.atom(13), ThmExpr.and_e(ThmExpr.atom(16), ThmExpr.atom(15))),
    )

    # Lemma 4: generic_format_round : P20 \/ P21 vs P21 \/ P20
    src4 = ThmExpr.or_e(ThmExpr.atom(20), ThmExpr.atom(21))
    dst4 = ThmExpr.or_e(ThmExpr.atom(21), ThmExpr.atom(20))

    # Lemma 5: sterbenz_exact : (P30 /\ P31) -> (P32 /\ P33)
    src5 = ThmExpr.imp_e(
        ThmExpr.and_e(ThmExpr.atom(30), ThmExpr.atom(31)),
        ThmExpr.and_e(ThmExpr.atom(32), ThmExpr.atom(33)),
    )
    if inject_spec_weakening:
        dst5 = ThmExpr.imp_e(ThmExpr.bot(), src5)  # BUG3a vacuous repair cheat!
    else:
        dst5 = ThmExpr.imp_e(
            ThmExpr.atom(31),
            ThmExpr.imp_e(ThmExpr.atom(30), ThmExpr.and_e(ThmExpr.atom(33), ThmExpr.atom(32))),
        )

    h0 = canonical_hash(src0)
    h1 = canonical_hash(src1)
    h2 = canonical_hash(src2)
    h3 = canonical_hash(src3)
    h4 = canonical_hash(src4)

    n0_dst = (h0 ^ 0x1) if inject_upstream_drift else canonical_hash(dst0)
    n0_deps: tuple[DepPin, ...] = (DepPin(upstream_id=2, pinned_hash=h2),) if inject_cycle else ()

    status_mid: DeclStatus = "frozen"
    return [
        DeclNode(0, "frozen", n0_deps, h0, n0_dst, True, 0, name="Flocq.F2R_0"),
        DeclNode(
            1,
            status_mid,
            (DepPin(0, h0),),
            h1,
            canonical_hash(dst1),
            True,
            0,
            name="Flocq.F2R_add_comm",
        ),
        DeclNode(
            2,
            status_mid,
            (DepPin(0, h0), DepPin(1, h1)),
            h2,
            canonical_hash(dst2),
            True,
            0,
            name="Flocq.ulp_ge_0",
        ),
        DeclNode(
            3,
            status_mid,
            (DepPin(1, h1), DepPin(2, h2)),
            h3,
            canonical_hash(dst3),
            True,
            0,
            name="Flocq.round_DN_le",
        ),
        DeclNode(
            4,
            status_mid,
            (DepPin(2, h2), DepPin(3, h3)),
            h4,
            canonical_hash(dst4),
            True,
            0,
            name="Flocq.generic_format_round",
        ),
        DeclNode(
            5,
            "pending",
            (DepPin(3, h3), DepPin(4, h4)),
            canonical_hash(src5),
            canonical_hash(dst5),
            True,
            0,
            name="Flocq.sterbenz_exact",
        ),
    ]
