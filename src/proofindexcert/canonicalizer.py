"""Law PI1: Modulo-Rewrite & Dependent-Safe Binder Permutation Canonicalizer.

Bit-exact Python implementation of Pure-Init Lean 4.37.0 ``ProofIndexCert.RewriteHash``,
plus a lightweight Lean theorem signature parser for strictly read-only Channel-1 audits.
"""

from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass

from proofindexcert.ir import (
    DependentSwapError,
    NonCommutativeMergeError,
    ScopeCaptureError,
    SortTag,
    ThmExpr,
    hash_expr,
    ty_has_free_var,
    well_scoped,
)


def sort_to_code(tag: SortTag) -> tuple[int, ...]:
    """Prefix-free structural sort code matching Lean ``RewriteHash.sortToCode``."""
    kind = tag.kind
    if kind == "prop":
        return (0,)
    if kind == "nat":
        return (1,)
    if kind == "int":
        return (2,)
    if kind == "uint32":
        return (3,)
    if kind == "bool":
        return (4,)
    return (5, tag.family_id, tag.arg_bvar)


def expr_to_code(expr: ThmExpr) -> tuple[int, ...]:
    """Prefix-free structural expression code matching Lean ``RewriteHash.exprToCode``."""
    op = expr.op
    if op == "top":
        return (0,)
    if op == "bot":
        return (1,)
    if op == "bvar":
        return (2, expr.idx)
    if op == "atom":
        return (3, expr.atom_id)
    if op == "natLit":
        return (4, expr.val)
    if op == "neg":
        assert expr.a is not None
        return (5, *expr_to_code(expr.a))
    if op == "and":
        assert expr.a is not None and expr.b is not None
        return (6, *expr_to_code(expr.a), *expr_to_code(expr.b))
    if op == "or":
        assert expr.a is not None and expr.b is not None
        return (7, *expr_to_code(expr.a), *expr_to_code(expr.b))
    if op == "imp":
        assert expr.a is not None and expr.b is not None
        return (8, *expr_to_code(expr.a), *expr_to_code(expr.b))
    if op == "eq":
        assert expr.a is not None and expr.b is not None
        return (9, *expr_to_code(expr.a), *expr_to_code(expr.b))
    if op == "add":
        assert expr.a is not None and expr.b is not None
        return (10, *expr_to_code(expr.a), *expr_to_code(expr.b))
    if op == "sub":
        assert expr.a is not None and expr.b is not None
        return (11, *expr_to_code(expr.a), *expr_to_code(expr.b))
    if op == "div":
        assert expr.a is not None and expr.b is not None
        return (12, *expr_to_code(expr.a), *expr_to_code(expr.b))
    assert expr.ty is not None and expr.body is not None
    return (13, *sort_to_code(expr.ty), *expr_to_code(expr.body))


def sort_cmp(a: SortTag, b: SortTag) -> int:
    """Return -1 (<), 0 (==), or +1 (>) matching Lean ``RewriteHash.sortCmp``."""
    ca = sort_to_code(a)
    cb = sort_to_code(b)
    return -1 if ca < cb else (1 if ca > cb else 0)


def expr_cmp(e1: ThmExpr, e2: ThmExpr) -> int:
    """Return -1 (<), 0 (==), or +1 (>) matching Lean ``RewriteHash.exprCmp``."""
    c1 = expr_to_code(e1)
    c2 = expr_to_code(e2)
    return -1 if c1 < c2 else (1 if c1 > c2 else 0)


def swap_idx(d: int, i: int) -> int:
    if i == d:
        return d + 1
    if i == d + 1:
        return d
    return i


def swap_sort_var(d: int, tag: SortTag) -> SortTag:
    if tag.kind == "depFamily":
        return SortTag.dep_family(tag.family_id, swap_idx(d, tag.arg_bvar))
    return tag


def swap_bvar01(d: int, expr: ThmExpr) -> ThmExpr:
    """Swap De Bruijn indices ``d`` and ``d + 1`` without variable capture."""
    op = expr.op
    if op in ("top", "bot", "atom", "natLit"):
        return expr
    if op == "bvar":
        return ThmExpr.bvar(swap_idx(d, expr.idx))
    if op == "neg":
        assert expr.a is not None
        return ThmExpr.neg(swap_bvar01(d, expr.a))
    if op in ("and", "or", "imp", "eq", "add", "sub", "div"):
        assert expr.a is not None and expr.b is not None
        return ThmExpr(op, a=swap_bvar01(d, expr.a), b=swap_bvar01(d, expr.b))
    assert expr.ty is not None and expr.body is not None
    return ThmExpr.forall_e(swap_sort_var(d, expr.ty), swap_bvar01(d + 1, expr.body))


def ty_shift_down0(tag: SortTag) -> SortTag:
    if tag.kind == "depFamily" and tag.arg_bvar > 0:
        return SortTag.dep_family(tag.family_id, tag.arg_bvar - 1)
    return tag


def ty_shift_up0(tag: SortTag) -> SortTag:
    if tag.kind == "depFamily":
        return SortTag.dep_family(tag.family_id, tag.arg_bvar + 1)
    return tag


def can_swap_binders(_ty_a: SortTag, ty_b: SortTag) -> bool:
    """Dependent-safety guard (PI1): swapping is permitted strictly iff ``0 not in FV(ty_b)``."""
    return not ty_has_free_var(ty_b, 0)


def assert_dependent_swap_safe(ty_a: SortTag, ty_b: SortTag) -> None:
    """Fail-closed guard raising ``DependentSwapError`` on illegal dependent swap (BUG1a)."""
    if not can_swap_binders(ty_a, ty_b):
        raise DependentSwapError(
            f"Illegal dependent-binder swap blocked (BUG1a): "
            f"inner sort {ty_b!r} depends on outer binder 0"
        )


def assert_commutative_op(op: str) -> None:
    """Fail-closed guard raising ``NonCommutativeMergeError`` on Imp/Sub/Div swap (BUG1b)."""
    if op not in ("and", "or", "eq", "add"):
        raise NonCommutativeMergeError(
            f"Operator {op!r} is non-commutative and cannot be merged symmetrically (BUG1b)"
        )


def swap_adj_once(expr: ThmExpr) -> ThmExpr:
    """Single bottom-up adjacent binder-swap pass matching Lean ``RewriteHash.swapAdjOnce``."""
    if expr.op != "forall":
        return expr
    assert expr.ty is not None and expr.body is not None
    ty_a = expr.ty
    body_swapped = swap_adj_once(expr.body)
    if body_swapped.op != "forall":
        return ThmExpr.forall_e(ty_a, body_swapped)
    assert body_swapped.ty is not None and body_swapped.body is not None
    ty_b = body_swapped.ty
    inner = body_swapped.body
    if can_swap_binders(ty_a, ty_b):
        ty_b_prime = ty_shift_down0(ty_b)
        ty_a_prime = ty_shift_up0(ty_a)
        swapped_inner = swap_bvar01(0, inner)
        cmp_s = sort_cmp(ty_a, ty_b_prime)
        if cmp_s > 0:
            return ThmExpr.forall_e(ty_b_prime, ThmExpr.forall_e(ty_a_prime, swapped_inner))
        if cmp_s == 0 and expr_cmp(inner, swapped_inner) > 0:
            return ThmExpr.forall_e(ty_b_prime, ThmExpr.forall_e(ty_a_prime, swapped_inner))
    return ThmExpr.forall_e(ty_a, ThmExpr.forall_e(ty_b, inner))


def binder_depth(expr: ThmExpr) -> int:
    depth = 0
    cur = expr
    while cur.op == "forall":
        depth += 1
        assert cur.body is not None
        cur = cur.body
    return depth


def sort_all_binders(expr: ThmExpr) -> ThmExpr:
    """Phase 1: recursively sort independent binder prefixes (``RewriteHash.sortAllBinders``)."""
    op = expr.op
    if op in ("top", "bot", "bvar", "atom", "natLit"):
        return expr
    if op == "neg":
        assert expr.a is not None
        return ThmExpr.neg(sort_all_binders(expr.a))
    if op in ("and", "or", "imp", "eq", "add", "sub", "div"):
        assert expr.a is not None and expr.b is not None
        return ThmExpr(op, a=sort_all_binders(expr.a), b=sort_all_binders(expr.b))
    assert expr.ty is not None and expr.body is not None
    cur = ThmExpr.forall_e(expr.ty, sort_all_binders(expr.body))
    passes = binder_depth(cur)
    for _ in range(passes):
        cur = swap_adj_once(cur)
    return cur


def _flatten_and(expr: ThmExpr) -> list[ThmExpr]:
    if expr.op == "and":
        assert expr.a is not None and expr.b is not None
        return _flatten_and(expr.a) + _flatten_and(expr.b)
    return [expr]


def _collect_imp_chain(expr: ThmExpr) -> tuple[list[ThmExpr], ThmExpr]:
    if expr.op == "imp":
        assert expr.a is not None and expr.b is not None
        hs, concl = _collect_imp_chain(expr.b)
        return (_flatten_and(expr.a) + hs, concl)
    return ([], expr)


def _build_imp_chain(hs: list[ThmExpr], concl: ThmExpr) -> ThmExpr:
    cur = concl
    for h in reversed(hs):
        cur = ThmExpr.imp_e(h, cur)
    return cur


def canon_body(expr: ThmExpr) -> ThmExpr:
    """Phase 2: currying, premise sorting & commutative orientation (``RewriteHash.canonBody``)."""
    op = expr.op
    if op in ("top", "bot", "bvar", "atom", "natLit"):
        return expr
    if op == "neg":
        assert expr.a is not None
        return ThmExpr.neg(canon_body(expr.a))
    if op == "and":
        assert expr.a is not None and expr.b is not None
        ca, cb = canon_body(expr.a), canon_body(expr.b)
        return ThmExpr.and_e(cb, ca) if expr_cmp(ca, cb) > 0 else ThmExpr.and_e(ca, cb)
    if op == "or":
        assert expr.a is not None and expr.b is not None
        ca, cb = canon_body(expr.a), canon_body(expr.b)
        return ThmExpr.or_e(cb, ca) if expr_cmp(ca, cb) > 0 else ThmExpr.or_e(ca, cb)
    if op == "eq":
        assert expr.a is not None and expr.b is not None
        ca, cb = canon_body(expr.a), canon_body(expr.b)
        return ThmExpr.eq_e(cb, ca) if expr_cmp(ca, cb) > 0 else ThmExpr.eq_e(ca, cb)
    if op == "add":
        assert expr.a is not None and expr.b is not None
        ca, cb = canon_body(expr.a), canon_body(expr.b)
        return ThmExpr.add_e(cb, ca) if expr_cmp(ca, cb) > 0 else ThmExpr.add_e(ca, cb)
    if op == "sub":
        assert expr.a is not None and expr.b is not None
        return ThmExpr.sub_e(canon_body(expr.a), canon_body(expr.b))
    if op == "div":
        assert expr.a is not None and expr.b is not None
        return ThmExpr.div_e(canon_body(expr.a), canon_body(expr.b))
    if op == "imp":
        assert expr.a is not None and expr.b is not None
        norm_a = canon_body(expr.a)
        norm_b = canon_body(expr.b)
        hs, concl = _collect_imp_chain(ThmExpr.imp_e(norm_a, norm_b))
        hs_sorted = sorted(hs, key=expr_to_code)
        return _build_imp_chain(hs_sorted, concl)
    assert expr.ty is not None and expr.body is not None
    return ThmExpr.forall_e(expr.ty, canon_body(expr.body))


def canonicalize(expr: ThmExpr, *, require_closed: bool = False) -> ThmExpr:
    """Two-phase confluent PI1 canonicalizer matching Lean ``RewriteHash.canonicalize``."""
    if require_closed and not well_scoped(expr, 0):
        raise ScopeCaptureError("Expression contains out-of-scope De Bruijn variable (ATK-03)")
    return canon_body(sort_all_binders(expr))


def canonical_hash(expr: ThmExpr, *, require_closed: bool = False) -> int:
    """Canonical modulo-rewrite structural theorem uint64 hash (``PI1``)."""
    return hash_expr(canonicalize(expr, require_closed=require_closed))


# ---------------------------------------------------------------------------
# Lightweight Lean 4 theorem signature parser for read-only Channel-1 audits
# ---------------------------------------------------------------------------

_BINDER_GROUP_RE = re.compile(r"([(\[{])\s*([^()\[\]{}:]+?)\s*:\s*([^()\[\]{}]+?)\s*([)\]}])")
_IDENT_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*\b")


def _stable_atom_id(token: str) -> int:
    digest = hashlib.blake2b(token.encode("utf-8"), digest_size=4).digest()
    return int.from_bytes(digest, "big")


def _classify_sort(sort_text: str, bound_vars: list[str]) -> SortTag:
    cleaned = sort_text.strip()
    if cleaned in ("Prop",):
        return SortTag.prop()
    if cleaned in ("Nat", "ℕ"):
        return SortTag.nat()
    if cleaned in ("Int", "ℤ"):
        return SortTag.int_()
    if cleaned in ("UInt32", "BitVec 32"):
        return SortTag.uint32()
    if cleaned in ("Bool",):
        return SortTag.bool_()
    # Check if any previously bound variable appears free in this sort expression -> dependent!
    tokens = set(_IDENT_RE.findall(cleaned))
    for depth_idx, bname in enumerate(reversed(bound_vars)):
        if bname in tokens:
            fam_id = _stable_atom_id(cleaned.split()[0])
            return SortTag.dep_family(fam_id, depth_idx)
    return (
        SortTag.prop() if ("→" in cleaned or "->" in cleaned or "↔" in cleaned) else SortTag.nat()
    )


def _parse_lean_formula_fragment(text: str, bound_vars: list[str]) -> ThmExpr:
    s = text.strip()
    while s.startswith("(") and s.endswith(")"):
        # Only strip outer balanced parens
        depth = 0
        balanced_outer = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    balanced_outer = False
                    break
        if balanced_outer:
            s = s[1:-1].strip()
        else:
            break
    if not s:
        return ThmExpr.top()
    if s in ("True", "true"):
        return ThmExpr.top()
    if s in ("False", "false"):
        return ThmExpr.bot()
    if s.isdigit():
        return ThmExpr.nat_lit(int(s))

    # Split top-level implication (right-associative: '→' or '->')
    def _find_top_level(op_strs: tuple[str, ...]) -> tuple[int, str] | None:
        depth = 0
        i = 0
        n = len(s)
        while i < n:
            ch = s[i]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0:
                for tok in op_strs:
                    if s.startswith(tok, i):
                        return (i, tok)
            i += 1
        return None

    # Precedence (lowest first): ↔ / <->, → / ->, ∨ / \/, ∧ / /\, =, +, -, /
    hit = _find_top_level((" ↔ ", " <-> "))
    if hit is not None:
        idx, tok = hit
        lhs = _parse_lean_formula_fragment(s[:idx], bound_vars)
        rhs = _parse_lean_formula_fragment(s[idx + len(tok) :], bound_vars)
        return ThmExpr.and_e(ThmExpr.imp_e(lhs, rhs), ThmExpr.imp_e(rhs, lhs))

    hit = _find_top_level((" → ", " -> "))
    if hit is not None:
        idx, tok = hit
        lhs = _parse_lean_formula_fragment(s[:idx], bound_vars)
        rhs = _parse_lean_formula_fragment(s[idx + len(tok) :], bound_vars)
        return ThmExpr.imp_e(lhs, rhs)

    hit = _find_top_level((" ∨ ", " \\/ "))
    if hit is not None:
        idx, tok = hit
        return ThmExpr.or_e(
            _parse_lean_formula_fragment(s[:idx], bound_vars),
            _parse_lean_formula_fragment(s[idx + len(tok) :], bound_vars),
        )

    hit = _find_top_level((" ∧ ", " /\\ "))
    if hit is not None:
        idx, tok = hit
        return ThmExpr.and_e(
            _parse_lean_formula_fragment(s[:idx], bound_vars),
            _parse_lean_formula_fragment(s[idx + len(tok) :], bound_vars),
        )

    hit = _find_top_level((" = ", " == "))
    if hit is not None:
        idx, tok = hit
        return ThmExpr.eq_e(
            _parse_lean_formula_fragment(s[:idx], bound_vars),
            _parse_lean_formula_fragment(s[idx + len(tok) :], bound_vars),
        )

    hit = _find_top_level((" + ",))
    if hit is not None:
        idx, tok = hit
        return ThmExpr.add_e(
            _parse_lean_formula_fragment(s[:idx], bound_vars),
            _parse_lean_formula_fragment(s[idx + len(tok) :], bound_vars),
        )

    hit = _find_top_level((" - ",))
    if hit is not None:
        idx, tok = hit
        return ThmExpr.sub_e(
            _parse_lean_formula_fragment(s[:idx], bound_vars),
            _parse_lean_formula_fragment(s[idx + len(tok) :], bound_vars),
        )

    hit = _find_top_level((" / ",))
    if hit is not None:
        idx, tok = hit
        return ThmExpr.div_e(
            _parse_lean_formula_fragment(s[:idx], bound_vars),
            _parse_lean_formula_fragment(s[idx + len(tok) :], bound_vars),
        )

    if s.startswith("¬") or s.startswith("!"):
        return ThmExpr.neg(_parse_lean_formula_fragment(s[1:], bound_vars))

    # Bound variable lookup (head of reversed bound_vars = De Bruijn 0)
    for depth_idx, bname in enumerate(reversed(bound_vars)):
        if s == bname:
            return ThmExpr.bvar(depth_idx)

    # Normalize alpha-bound identifiers inside opaque atomic predicates
    norm_tokens: list[str] = []
    for tok in re.findall(r"[A-Za-z0-9_']+|[^\s]", s):
        if tok in bound_vars:
            db_idx = len(bound_vars) - 1 - bound_vars[::-1].index(tok)
            db_idx = len(bound_vars) - 1 - db_idx
            norm_tokens.append(f"#{db_idx}")
        else:
            norm_tokens.append(tok)
    return ThmExpr.atom(_stable_atom_id(" ".join(norm_tokens)))


@dataclass(frozen=True, slots=True)
class ParsedLeanTheorem:
    """Lightweight structured representation of a Lean 4 theorem/lemma header."""

    name: str
    expr: ThmExpr
    raw_signature: str
    binder_count: int


def parse_lean_theorem_signature(name: str, binder_block: str, ret_type: str) -> ParsedLeanTheorem:
    """Parse a Lean 4 theorem header ``(binders) : ret_type`` into ``ProofIndexIR`` ``ThmExpr``."""
    bound_vars: list[str] = []
    binder_sorts: list[SortTag] = []
    hypotheses: list[ThmExpr] = []

    for match in _BINDER_GROUP_RE.finditer(binder_block):
        open_ch, names_str, ty_str, _close_ch = match.groups()
        # Skip typeclass instances `[DecidableEq α]` from value binders
        if open_ch == "[":
            continue
        names = [n for n in names_str.strip().split() if n and n != "_"]
        ty_clean = ty_str.strip()
        is_prop_hyp = any(
            sym in ty_clean for sym in ("=", "≤", "<", "≥", ">", "∧", "∨", "→", "↔", "≠", "∈")
        )
        if is_prop_hyp and len(names) == 1:
            hypotheses.append(_parse_lean_formula_fragment(ty_clean, bound_vars))
            continue
        for var_name in names:
            sort_tag = _classify_sort(ty_clean, bound_vars)
            binder_sorts.append(sort_tag)
            bound_vars.append(var_name)

    body = _parse_lean_formula_fragment(ret_type.strip(), bound_vars)
    for hyp in reversed(hypotheses):
        body = ThmExpr.imp_e(hyp, body)
    for sort_tag in reversed(binder_sorts):
        body = ThmExpr.forall_e(sort_tag, body)

    raw_sig = f"{binder_block.strip()} : {ret_type.strip()}".strip()
    return ParsedLeanTheorem(
        name=name,
        expr=body,
        raw_signature=raw_sig,
        binder_count=len(binder_sorts),
    )
