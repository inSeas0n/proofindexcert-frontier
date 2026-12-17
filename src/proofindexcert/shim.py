"""Drop-in Law 5A1 Public Python API & CI Linter Gate for ProofIndexCert."""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Mapping, Sequence
from dataclasses import dataclass

from proofindexcert.canonicalizer import (
    assert_commutative_op,
    assert_dependent_swap_safe,
    canonical_hash,
    canonicalize,
)
from proofindexcert.ir import (
    DeclNode,
    DependentSwapError,
    NonCommutativeMergeError,
    ProofIndexCertError,
    SchemaValidationError,
    ScopeCaptureError,
    SmtGuardViolationError,
    SolverUnknownError,
    SortTag,
    SpecAlignmentError,
    ThmExpr,
    VacuousProofError,
    u64_to_hex,
)
from proofindexcert.native_bridge import NativeBridge
from proofindexcert.repo_dag import RepoAlignmentReport, verify_repo_dag
from proofindexcert.smtlink_compiler import (
    SmtCompileResult,
    SmtlinkCompiler,
    SmtSortName,
    SmtTerm,
)


@dataclass(frozen=True, slots=True)
class DuplicateTheoremReport:
    """Result of modulo-rewrite & binder-permutation duplicate theorem detection."""

    total_theorems: int
    unique_canonical: int
    duplicate_clusters: tuple[tuple[str, tuple[str, ...]], ...]
    bucket_digest: str


def canonical_theorem_hash(expr: ThmExpr, *, require_closed: bool = True) -> tuple[str, ThmExpr]:
    """Compute the certified ``PI1`` canonical theorem hash (16-hex) and canonical AST."""
    canon = canonicalize(expr, require_closed=require_closed)
    return u64_to_hex(canonical_hash(expr, require_closed=require_closed)), canon


def find_duplicate_theorems(
    named_theorems: Mapping[str, ThmExpr],
    *,
    require_closed: bool = False,
    bridge: NativeBridge | None = None,
) -> DuplicateTheoremReport:
    """Detect semantically duplicate theorems modulo currying, rewrites & independent binders."""
    nb = bridge if bridge is not None else NativeBridge(require_native=False)
    names = list(named_theorems.keys())
    canon_exprs = [canonicalize(named_theorems[n], require_closed=require_closed) for n in names]
    hashes = nb.hash_expr_batch(canon_exprs, backend="avx512")
    stats = nb.dedup_hashes(hashes, return_cluster_ids=False)

    groups: dict[int, list[str]] = defaultdict(list)
    for name, h in zip(names, hashes, strict=True):
        groups[h].append(name)

    dup_clusters = tuple(
        (u64_to_hex(h), tuple(members))
        for h, members in sorted(groups.items(), key=lambda kv: (-len(kv[1]), kv[0]))
        if len(members) >= 2
    )
    return DuplicateTheoremReport(
        total_theorems=len(names),
        unique_canonical=stats.unique_count,
        duplicate_clusters=dup_clusters,
        bucket_digest=u64_to_hex(stats.bucket_digest),
    )


def compile_to_smtlib_certified(
    *,
    variables: dict[str, SmtSortName],
    hypotheses: Sequence[SmtTerm],
    goal: SmtTerm,
    timeout_ms: int = 5000,
) -> SmtCompileResult:
    """Compile and certify a typed obligation via ``Smtlink 3`` (PI2) + ``SAT(H)`` gate (PI4)."""
    compiler = SmtlinkCompiler(timeout_ms=timeout_ms)
    return compiler.compile_and_certify(
        variables=variables,
        hypotheses=hypotheses,
        goal=goal,
        enforce_guards=True,
        require_anti_vacuity=True,
    )


def verify_repo_translation_dag(
    nodes: Sequence[DeclNode],
    *,
    fail_closed: bool = True,
    bridge: NativeBridge | None = None,
) -> RepoAlignmentReport:
    """Certify a ``FormalWeaver`` translation DAG (acyclic, frozen upstreams, PI1 spec aligned)."""
    return verify_repo_dag(nodes, bridge=bridge, fail_closed=fail_closed)


def ci_linter_gate(
    named_theorems: Mapping[str, ThmExpr],
    *,
    dag_nodes: Sequence[DeclNode] | None = None,
    allow_duplicates: bool = False,
) -> dict[str, object]:
    """Fail-closed CI linter gate checking both modulo-rewrite duplicates and repo DAG alignment."""
    dup_report = find_duplicate_theorems(named_theorems)
    dag_report = verify_repo_dag(dag_nodes, fail_closed=False) if dag_nodes is not None else None
    failures: list[str] = []
    if not allow_duplicates and dup_report.duplicate_clusters:
        failures.append(
            f"Detected {len(dup_report.duplicate_clusters)} modulo-rewrite duplicate cluster(s)"
        )
    if dag_report is not None and not dag_report.passed:
        failures.extend(dag_report.violations)
    if failures:
        raise ProofIndexCertError("CI linter gate failed: " + "; ".join(failures))
    return {
        "passed": True,
        "total_theorems": dup_report.total_theorems,
        "unique_canonical": dup_report.unique_canonical,
        "duplicate_clusters": len(dup_report.duplicate_clusters),
        "dag_passed": True if dag_report is None else dag_report.passed,
    }


__all__ = [
    "DependentSwapError",
    "DuplicateTheoremReport",
    "NonCommutativeMergeError",
    "ProofIndexCertError",
    "RepoAlignmentReport",
    "SchemaValidationError",
    "ScopeCaptureError",
    "SmtCompileResult",
    "SmtGuardViolationError",
    "SolverUnknownError",
    "SortTag",
    "SpecAlignmentError",
    "ThmExpr",
    "VacuousProofError",
    "assert_commutative_op",
    "assert_dependent_swap_safe",
    "canonical_theorem_hash",
    "ci_linter_gate",
    "compile_to_smtlib_certified",
    "find_duplicate_theorems",
    "verify_repo_translation_dag",
]
