"""Standalone Pure-Init Lean 4.37.0 certificate emitter for verified ProofIndexCert results."""

from __future__ import annotations

from collections.abc import Sequence

from proofindexcert.canonicalizer import canonicalize
from proofindexcert.ir import DeclNode, SortTag, ThmExpr


def _lean_sort(tag: SortTag) -> str:
    if tag.kind == "depFamily":
        return f"(.depFamily {tag.family_id} {tag.arg_bvar})"
    return f".{tag.kind}"


def _lean_expr(expr: ThmExpr) -> str:
    op = expr.op
    if op == "top":
        return ".top"
    if op == "bot":
        return ".bot"
    if op == "bvar":
        return f"(.bvar {expr.idx})"
    if op == "atom":
        return f"(.atom {expr.atom_id})"
    if op == "natLit":
        return f"(.natLit {expr.val})"
    if op == "neg":
        assert expr.a is not None
        return f"(.neg {_lean_expr(expr.a)})"
    if op in ("and", "or", "imp", "eq", "add", "sub", "div"):
        assert expr.a is not None and expr.b is not None
        ctor = f"{op}E"
        return f"(.{ctor} {_lean_expr(expr.a)} {_lean_expr(expr.b)})"
    assert expr.ty is not None and expr.body is not None
    return f"(.forallE {_lean_sort(expr.ty)} {_lean_expr(expr.body)})"


def emit_equivalence_certificate_lean(theorem_name: str, lhs: ThmExpr, rhs: ThmExpr) -> str:
    """Emit a Pure-Init Lean 4.37.0 cert proving ``canonicalHash lhs = canonicalHash rhs``."""
    c_lhs = canonicalize(lhs)
    c_rhs = canonicalize(rhs)
    if c_lhs != c_rhs:
        raise ValueError(
            "Cannot emit equivalence certificate: lhs and rhs do not share a PI1 canonical form"
        )
    return "\n".join(
        [
            "import ProofIndexCert.RewriteHash",
            "",
            "open ProofIndexCert.IR ProofIndexCert.RewriteHash",
            "",
            f"def {theorem_name}_lhs : ThmExpr := {_lean_expr(lhs)}",
            f"def {theorem_name}_rhs : ThmExpr := {_lean_expr(rhs)}",
            "",
            f"theorem {theorem_name}_canon_eq :",
            f"    canonicalize {theorem_name}_lhs = canonicalize {theorem_name}_rhs := rfl",
            "",
            f"theorem {theorem_name}_hash_eq :",
            f"    canonicalHash {theorem_name}_lhs = canonicalHash {theorem_name}_rhs :=",
            f"  congrArg hashExpr {theorem_name}_canon_eq",
            "",
        ]
    )


def emit_dag_alignment_certificate_lean(cert_name: str, nodes: Sequence[DeclNode]) -> str:
    """Emit a Pure-Init Lean 4.37.0 certificate checking ``checkNodeAlignedBool`` per node."""
    lines = [
        "import ProofIndexCert.RepoDAGAlignment",
        "",
        "open ProofIndexCert.RepoDAGAlignment",
        "",
    ]
    for nd in nodes:
        deps_str = ", ".join(
            f"{{ upstreamId := {p.upstream_id}, pinnedHash := 0x{p.pinned_hash:016x} }}"
            for p in nd.deps
        )
        comp_lit = "true" if nd.compiled_ok else "false"
        lines.extend(
            [
                f"def {cert_name}_node_{nd.id} : DeclNode :=",
                f"  {{ id := {nd.id}, status := .{nd.status}, deps := [{deps_str}],",
                f"    srcHash := 0x{nd.src_hash:016x}, dstHash := 0x{nd.dst_hash:016x},",
                f"    compiledOk := {comp_lit}, sorryCount := {nd.sorry_count} }}",
                "",
                f"theorem {cert_name}_node_{nd.id}_aligned :",
                f"    checkNodeAlignedBool {cert_name}_node_{nd.id} = true := rfl",
                "",
            ]
        )
    return "\n".join(lines)
