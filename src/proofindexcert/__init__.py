"""ProofIndexCert v1.0.0: Proof-Carrying Modulo-Rewrite Theorem Hashing & Repo Alignment."""

from proofindexcert.canonicalizer import canonical_hash, canonicalize
from proofindexcert.ir import (
    DeclNode,
    DependentSwapError,
    DepPin,
    NamedThmExpr,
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
)
from proofindexcert.shim import (
    canonical_theorem_hash,
    ci_linter_gate,
    compile_to_smtlib_certified,
    find_duplicate_theorems,
    verify_repo_translation_dag,
)
from proofindexcert.smtlink_compiler import SmtTerm
from proofindexcert.verify import verify_golden_vectors_3way

__version__ = "1.0.0"

__all__ = [
    "DeclNode",
    "DepPin",
    "DependentSwapError",
    "NamedThmExpr",
    "NonCommutativeMergeError",
    "ProofIndexCertError",
    "SchemaValidationError",
    "ScopeCaptureError",
    "SmtGuardViolationError",
    "SmtTerm",
    "SolverUnknownError",
    "SortTag",
    "SpecAlignmentError",
    "ThmExpr",
    "VacuousProofError",
    "__version__",
    "canonical_hash",
    "canonical_theorem_hash",
    "canonicalize",
    "ci_linter_gate",
    "compile_to_smtlib_certified",
    "find_duplicate_theorems",
    "verify_golden_vectors_3way",
    "verify_repo_translation_dag",
]
