"""ProofIndexIR: Core AST, De Bruijn compilation, SplitMix64/Merkle hashing & JSON codecs.

Bit-exact mirror of Pure-Init Lean 4.37.0 ``ProofIndexCert.IR`` and
``ProofIndexCert.RepoDAGAlignment``. Rejects unknown schema keys fail-closed.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any, Final, Literal

MASK64: Final[int] = 0xFFFFFFFFFFFFFFFF
MIX_C1: Final[int] = 0x9E3779B97F4A7C15
MIX_C2: Final[int] = 0x517CC1B727220A95
SPLITMIX_M1: Final[int] = 0xBF58476D1CE4E5B9
SPLITMIX_M2: Final[int] = 0x94D049BB133111EB
UNARY_PAD: Final[int] = 0x6A09E667F3BCC908

# Op tags matching ProofIndexCert.IR.hashExpr & csrc/proofindexcert_avx512.h
TAG_TOP: Final[int] = 0x00
TAG_BOT: Final[int] = 0x01
TAG_BVAR: Final[int] = 0x02
TAG_ATOM: Final[int] = 0x03
TAG_NATLIT: Final[int] = 0x04
TAG_NEG: Final[int] = 0x05
TAG_AND: Final[int] = 0x06
TAG_OR: Final[int] = 0x07
TAG_IMP: Final[int] = 0x08
TAG_EQ: Final[int] = 0x09
TAG_ADD: Final[int] = 0x0A
TAG_SUB: Final[int] = 0x0B
TAG_DIV: Final[int] = 0x0C
TAG_FORALL: Final[int] = 0x0D

# Sort tags
TAG_SORT_PROP: Final[int] = 0x100
TAG_SORT_NAT: Final[int] = 0x101
TAG_SORT_INT: Final[int] = 0x102
TAG_SORT_UINT32: Final[int] = 0x103
TAG_SORT_BOOL: Final[int] = 0x104
TAG_SORT_DEPFAMILY: Final[int] = 0x105

# RepoDAG Merkle tags
TAG_DAG_NODE_BASE: Final[int] = 0x200
TAG_DAG_DEP_FOLD: Final[int] = 0x201
TAG_DAG_DEP_PIN: Final[int] = 0x202
TAG_DAG_HASH_PAIR: Final[int] = 0x203
TAG_DAG_REPO_FOLD: Final[int] = 0x204


class ProofIndexCertError(Exception):
    """Base fail-closed exception for all ProofIndexCert violations."""


class SchemaValidationError(ProofIndexCertError):
    """Raised when an input JSON/IR schema has unknown keys, wrong types, or invalid digests."""


class DependentSwapError(ProofIndexCertError):
    """Raised when an illegal dependent-binder swap x in FV(B) is attempted (BUG1a)."""


class NonCommutativeMergeError(ProofIndexCertError):
    """Raised when a non-commutative operator (Imp/Sub/Div) is illegally merged (BUG1b)."""


class ScopeCaptureError(ProofIndexCertError):
    """Raised when De Bruijn scoping or alpha-normalization detects free/captured binders."""


class SmtGuardViolationError(ProofIndexCertError):
    """Raised when Smtlink-3 lowering lacks a required domain guard or fails discharge (PI2)."""


class SpecAlignmentError(ProofIndexCertError):
    """Raised when a FormalWeaver DAG node fails acyclicity, frozen-upstream, or alignment (PI3)."""


class VacuousProofError(ProofIndexCertError):
    """Raised when mandatory SAT(H) anti-vacuity inhabitation fails (PI4 / BUG4)."""


class SolverUnknownError(ProofIndexCertError):
    """Raised fail-closed whenever Z3 returns unknown or times out."""


SortKind = Literal["prop", "nat", "int", "uint32", "bool", "depFamily"]
ExprOp = Literal[
    "top",
    "bot",
    "bvar",
    "atom",
    "natLit",
    "neg",
    "and",
    "or",
    "imp",
    "eq",
    "add",
    "sub",
    "div",
    "forall",
]
DeclStatus = Literal["pending", "frozen"]


def _check_nonneg_int(val: Any, field: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int) or val < 0:
        raise SchemaValidationError(f"Field '{field}' must be a non-negative int, got {val!r}")
    return val


def _check_exact_keys(obj: Mapping[str, Any], expected: set[str], ctx: str) -> None:
    keys = set(obj.keys())
    unknown = keys - expected
    missing = expected - keys
    if unknown:
        raise SchemaValidationError(f"Unknown schema keys in {ctx}: {sorted(unknown)}")
    if missing:
        raise SchemaValidationError(f"Missing required schema keys in {ctx}: {sorted(missing)}")


@dataclass(frozen=True, slots=True)
class SortTag:
    """Sort annotation supporting non-dependent sorts and dependent type families."""

    kind: SortKind
    family_id: int = 0
    arg_bvar: int = 0

    def __post_init__(self) -> None:
        if self.kind not in ("prop", "nat", "int", "uint32", "bool", "depFamily"):
            raise SchemaValidationError(f"Invalid SortTag kind: {self.kind!r}")
        _check_nonneg_int(self.family_id, "family_id")
        _check_nonneg_int(self.arg_bvar, "arg_bvar")

    @classmethod
    def prop(cls) -> SortTag:
        return cls("prop")

    @classmethod
    def nat(cls) -> SortTag:
        return cls("nat")

    @classmethod
    def int_(cls) -> SortTag:
        return cls("int")

    @classmethod
    def uint32(cls) -> SortTag:
        return cls("uint32")

    @classmethod
    def bool_(cls) -> SortTag:
        return cls("bool")

    @classmethod
    def dep_family(cls, family_id: int, arg_bvar: int) -> SortTag:
        return cls("depFamily", family_id=family_id, arg_bvar=arg_bvar)

    def to_dict(self) -> dict[str, Any]:
        if self.kind == "depFamily":
            return {
                "kind": "depFamily",
                "family_id": self.family_id,
                "arg_bvar": self.arg_bvar,
            }
        return {"kind": self.kind}

    @classmethod
    def from_dict(cls, data: Any) -> SortTag:
        if not isinstance(data, Mapping):
            raise SchemaValidationError(f"SortTag must be a JSON object, got {type(data).__name__}")
        kind = data.get("kind")
        if kind in ("prop", "nat", "int", "uint32", "bool"):
            _check_exact_keys(data, {"kind"}, "SortTag")
            return cls(kind)
        if kind == "depFamily":
            _check_exact_keys(data, {"kind", "family_id", "arg_bvar"}, "SortTag(depFamily)")
            return cls(
                "depFamily",
                family_id=_check_nonneg_int(data["family_id"], "family_id"),
                arg_bvar=_check_nonneg_int(data["arg_bvar"], "arg_bvar"),
            )
        raise SchemaValidationError(f"Unknown SortTag kind: {kind!r}")


@dataclass(frozen=True, slots=True)
class ThmExpr:
    """Well-scoped De Bruijn theorem expression AST (``ProofIndexIR``)."""

    op: ExprOp
    idx: int = 0
    atom_id: int = 0
    val: int = 0
    a: ThmExpr | None = None
    b: ThmExpr | None = None
    ty: SortTag | None = None
    body: ThmExpr | None = None

    @classmethod
    def top(cls) -> ThmExpr:
        return cls("top")

    @classmethod
    def bot(cls) -> ThmExpr:
        return cls("bot")

    @classmethod
    def bvar(cls, idx: int) -> ThmExpr:
        return cls("bvar", idx=_check_nonneg_int(idx, "idx"))

    @classmethod
    def atom(cls, atom_id: int) -> ThmExpr:
        return cls("atom", atom_id=_check_nonneg_int(atom_id, "id"))

    @classmethod
    def nat_lit(cls, val: int) -> ThmExpr:
        return cls("natLit", val=_check_nonneg_int(val, "val"))

    @classmethod
    def neg(cls, a: ThmExpr) -> ThmExpr:
        return cls("neg", a=a)

    @classmethod
    def and_e(cls, a: ThmExpr, b: ThmExpr) -> ThmExpr:
        return cls("and", a=a, b=b)

    @classmethod
    def or_e(cls, a: ThmExpr, b: ThmExpr) -> ThmExpr:
        return cls("or", a=a, b=b)

    @classmethod
    def imp_e(cls, a: ThmExpr, b: ThmExpr) -> ThmExpr:
        return cls("imp", a=a, b=b)

    @classmethod
    def eq_e(cls, a: ThmExpr, b: ThmExpr) -> ThmExpr:
        return cls("eq", a=a, b=b)

    @classmethod
    def add_e(cls, a: ThmExpr, b: ThmExpr) -> ThmExpr:
        return cls("add", a=a, b=b)

    @classmethod
    def sub_e(cls, a: ThmExpr, b: ThmExpr) -> ThmExpr:
        return cls("sub", a=a, b=b)

    @classmethod
    def div_e(cls, a: ThmExpr, b: ThmExpr) -> ThmExpr:
        return cls("div", a=a, b=b)

    @classmethod
    def forall_e(cls, ty: SortTag, body: ThmExpr) -> ThmExpr:
        return cls("forall", ty=ty, body=body)

    def to_dict(self) -> dict[str, Any]:
        op = self.op
        if op in ("top", "bot"):
            return {"op": op}
        if op == "bvar":
            return {"op": "bvar", "idx": self.idx}
        if op == "atom":
            return {"op": "atom", "id": self.atom_id}
        if op == "natLit":
            return {"op": "natLit", "val": self.val}
        if op == "neg":
            assert self.a is not None
            return {"op": "neg", "a": self.a.to_dict()}
        if op in ("and", "or", "imp", "eq", "add", "sub", "div"):
            assert self.a is not None and self.b is not None
            return {"op": op, "a": self.a.to_dict(), "b": self.b.to_dict()}
        if op == "forall":
            assert self.ty is not None and self.body is not None
            return {"op": "forall", "ty": self.ty.to_dict(), "body": self.body.to_dict()}
        raise SchemaValidationError(f"Unsupported op: {op!r}")

    @classmethod
    def from_dict(cls, data: Any) -> ThmExpr:
        if not isinstance(data, Mapping):
            raise SchemaValidationError(f"ThmExpr must be a JSON object, got {type(data).__name__}")
        op = data.get("op")
        if op in ("top", "bot"):
            _check_exact_keys(data, {"op"}, f"ThmExpr({op})")
            return cls(op)
        if op == "bvar":
            _check_exact_keys(data, {"op", "idx"}, "ThmExpr(bvar)")
            return cls.bvar(_check_nonneg_int(data["idx"], "idx"))
        if op == "atom":
            _check_exact_keys(data, {"op", "id"}, "ThmExpr(atom)")
            return cls.atom(_check_nonneg_int(data["id"], "id"))
        if op == "natLit":
            _check_exact_keys(data, {"op", "val"}, "ThmExpr(natLit)")
            return cls.nat_lit(_check_nonneg_int(data["val"], "val"))
        if op == "neg":
            _check_exact_keys(data, {"op", "a"}, "ThmExpr(neg)")
            return cls.neg(cls.from_dict(data["a"]))
        if op in ("and", "or", "imp", "eq", "add", "sub", "div"):
            _check_exact_keys(data, {"op", "a", "b"}, f"ThmExpr({op})")
            return cls(op, a=cls.from_dict(data["a"]), b=cls.from_dict(data["b"]))
        if op == "forall":
            _check_exact_keys(data, {"op", "ty", "body"}, "ThmExpr(forall)")
            return cls.forall_e(SortTag.from_dict(data["ty"]), cls.from_dict(data["body"]))
        raise SchemaValidationError(f"Unknown ThmExpr op: {op!r}")


NamedOp = Literal[
    "top",
    "bot",
    "var",
    "atom",
    "natLit",
    "neg",
    "and",
    "or",
    "imp",
    "eq",
    "add",
    "sub",
    "div",
    "forall",
]


@dataclass(frozen=True, slots=True)
class NamedThmExpr:
    """Named front-end theorem AST prior to scope-checked De Bruijn alpha-normalization."""

    op: NamedOp
    name: str = ""
    atom_id: int = 0
    val: int = 0
    a: NamedThmExpr | None = None
    b: NamedThmExpr | None = None
    ty: SortTag | None = None
    body: NamedThmExpr | None = None

    @classmethod
    def var(cls, name: str) -> NamedThmExpr:
        return cls("var", name=name)

    @classmethod
    def forall_e(cls, name: str, ty: SortTag, body: NamedThmExpr) -> NamedThmExpr:
        return cls("forall", name=name, ty=ty, body=body)


def to_debruijn(expr: NamedThmExpr, ctx: tuple[str, ...] = ()) -> ThmExpr:
    """Compile a named theorem expression into De Bruijn ``ThmExpr`` (fail-closed on free vars)."""
    op = expr.op
    if op == "top":
        return ThmExpr.top()
    if op == "bot":
        return ThmExpr.bot()
    if op == "var":
        for idx, bound in enumerate(ctx):
            if bound == expr.name:
                return ThmExpr.bvar(idx)
        raise ScopeCaptureError(f"Unbound variable {expr.name!r} in context {ctx!r}")
    if op == "atom":
        return ThmExpr.atom(expr.atom_id)
    if op == "natLit":
        return ThmExpr.nat_lit(expr.val)
    if op == "neg":
        assert expr.a is not None
        return ThmExpr.neg(to_debruijn(expr.a, ctx))
    if op in ("and", "or", "imp", "eq", "add", "sub", "div"):
        assert expr.a is not None and expr.b is not None
        return ThmExpr(op, a=to_debruijn(expr.a, ctx), b=to_debruijn(expr.b, ctx))
    if op == "forall":
        assert expr.ty is not None and expr.body is not None
        if not ty_scoped(len(ctx), expr.ty):
            raise ScopeCaptureError(
                f"SortTag {expr.ty!r} references out-of-scope De Bruijn binder at depth {len(ctx)}"
            )
        return ThmExpr.forall_e(expr.ty, to_debruijn(expr.body, (expr.name, *ctx)))
    raise SchemaValidationError(f"Unsupported NamedThmExpr op: {op!r}")


def ty_has_free_var(tag: SortTag, k: int) -> bool:
    """Return True iff De Bruijn index ``k`` occurs free in ``SortTag``."""
    return tag.kind == "depFamily" and tag.arg_bvar == k


def ty_scoped(depth: int, tag: SortTag) -> bool:
    """Return True iff every free De Bruijn index in ``tag`` is strictly ``< depth``."""
    if tag.kind == "depFamily":
        return tag.arg_bvar < depth
    return True


def well_scoped(expr: ThmExpr, depth: int = 0) -> bool:
    """Return True iff every De Bruijn index in ``expr`` is strictly ``< depth``."""
    op = expr.op
    if op in ("top", "bot", "atom", "natLit"):
        return True
    if op == "bvar":
        return expr.idx < depth
    if op == "neg":
        assert expr.a is not None
        return well_scoped(expr.a, depth)
    if op in ("and", "or", "imp", "eq", "add", "sub", "div"):
        assert expr.a is not None and expr.b is not None
        return well_scoped(expr.a, depth) and well_scoped(expr.b, depth)
    if op == "forall":
        assert expr.ty is not None and expr.body is not None
        return ty_scoped(depth, expr.ty) and well_scoped(expr.body, depth + 1)
    return False


def splitmix64(x: int) -> int:
    """Exact 64-bit SplitMix64 finalizer matching Lean 4.37.0 and C++20/AVX-512."""
    x &= MASK64
    z1 = ((x ^ (x >> 30)) * SPLITMIX_M1) & MASK64
    z2 = ((z1 ^ (z1 >> 27)) * SPLITMIX_M2) & MASK64
    return (z2 ^ (z2 >> 31)) & MASK64


def mix2(tag: int, a: int, b: int) -> int:
    """Exact 2-input domain-separated SplitMix64/Merkle mixer."""
    h0 = splitmix64((tag + MIX_C1) & MASK64)
    h1 = splitmix64(h0 ^ ((a + MIX_C1) & MASK64))
    return splitmix64(h1 ^ ((b + MIX_C2) & MASK64))


def u64_to_hex(x: int) -> str:
    """Format a uint64 as 16-char lowercase hex matching Lean ``u64ToHex``."""
    return f"{x & MASK64:016x}"


def hex_to_u64(s: str) -> int:
    """Parse a 16-char lowercase hex uint64 string strictly."""
    if not isinstance(s, str) or len(s) != 16:
        raise SchemaValidationError(f"Expected 16-char hex uint64 string, got {s!r}")
    try:
        return int(s, 16)
    except ValueError as exc:
        raise SchemaValidationError(f"Invalid hex uint64 string: {s!r}") from exc


def hash_sort_tag(tag: SortTag) -> int:
    """Deterministic structural uint64 hash of ``SortTag``."""
    kind = tag.kind
    if kind == "prop":
        return mix2(TAG_SORT_PROP, 0, 0)
    if kind == "nat":
        return mix2(TAG_SORT_NAT, 0, 0)
    if kind == "int":
        return mix2(TAG_SORT_INT, 0, 0)
    if kind == "uint32":
        return mix2(TAG_SORT_UINT32, 0, 0)
    if kind == "bool":
        return mix2(TAG_SORT_BOOL, 0, 0)
    if kind == "depFamily":
        return mix2(TAG_SORT_DEPFAMILY, tag.family_id & MASK64, tag.arg_bvar & MASK64)
    raise SchemaValidationError(f"Unknown SortTag kind: {kind!r}")


_BINARY_TAGS: Final[dict[str, int]] = {
    "and": TAG_AND,
    "or": TAG_OR,
    "imp": TAG_IMP,
    "eq": TAG_EQ,
    "add": TAG_ADD,
    "sub": TAG_SUB,
    "div": TAG_DIV,
}


def hash_expr(expr: ThmExpr) -> int:
    """Deterministic bottom-up Merkle uint64 hash matching Lean ``ProofIndexCert.IR.hashExpr``."""
    op = expr.op
    if op == "top":
        return mix2(TAG_TOP, 0, 0)
    if op == "bot":
        return mix2(TAG_BOT, 0, 0)
    if op == "bvar":
        return mix2(TAG_BVAR, expr.idx & MASK64, 0)
    if op == "atom":
        return mix2(TAG_ATOM, expr.atom_id & MASK64, 0)
    if op == "natLit":
        return mix2(TAG_NATLIT, expr.val & MASK64, 0)
    if op == "neg":
        assert expr.a is not None
        return mix2(TAG_NEG, hash_expr(expr.a), UNARY_PAD)
    if op in _BINARY_TAGS:
        assert expr.a is not None and expr.b is not None
        return mix2(_BINARY_TAGS[op], hash_expr(expr.a), hash_expr(expr.b))
    if op == "forall":
        assert expr.ty is not None and expr.body is not None
        return mix2(TAG_FORALL, hash_sort_tag(expr.ty), hash_expr(expr.body))
    raise SchemaValidationError(f"Unknown ThmExpr op: {op!r}")


def eval_val(rho: Callable[[int], int], expr: ThmExpr) -> int:
    """Natural-number saturating value evaluator matching Lean ``evalVal``."""
    op = expr.op
    if op == "bvar":
        return max(0, rho(expr.idx))
    if op == "natLit":
        return expr.val
    if op == "add":
        assert expr.a is not None and expr.b is not None
        return eval_val(rho, expr.a) + eval_val(rho, expr.b)
    if op == "sub":
        assert expr.a is not None and expr.b is not None
        return max(0, eval_val(rho, expr.a) - eval_val(rho, expr.b))
    if op == "div":
        assert expr.a is not None and expr.b is not None
        den = eval_val(rho, expr.b)
        return 0 if den == 0 else eval_val(rho, expr.a) // den
    return 0


def eval_bool(
    alpha: Callable[[int], bool],
    rho: Callable[[int], int],
    dom_bound: int,
    expr: ThmExpr,
) -> bool:
    """Executable finite boolean evaluator matching Lean ``ProofIndexCert.IR.evalBool``."""
    op = expr.op
    if op == "top":
        return True
    if op == "bot":
        return False
    if op == "bvar":
        return rho(expr.idx) != 0
    if op == "atom":
        return bool(alpha(expr.atom_id))
    if op == "natLit":
        return expr.val != 0
    if op == "neg":
        assert expr.a is not None
        return not eval_bool(alpha, rho, dom_bound, expr.a)
    if op == "and":
        assert expr.a is not None and expr.b is not None
        return eval_bool(alpha, rho, dom_bound, expr.a) and eval_bool(alpha, rho, dom_bound, expr.b)
    if op == "or":
        assert expr.a is not None and expr.b is not None
        return eval_bool(alpha, rho, dom_bound, expr.a) or eval_bool(alpha, rho, dom_bound, expr.b)
    if op == "imp":
        assert expr.a is not None and expr.b is not None
        return (not eval_bool(alpha, rho, dom_bound, expr.a)) or eval_bool(
            alpha, rho, dom_bound, expr.b
        )
    if op == "eq":
        assert expr.a is not None and expr.b is not None
        return eval_val(rho, expr.a) == eval_val(rho, expr.b)
    if op == "add":
        assert expr.a is not None and expr.b is not None
        return (eval_val(rho, expr.a) + eval_val(rho, expr.b)) != 0
    if op == "sub":
        assert expr.a is not None and expr.b is not None
        return max(0, eval_val(rho, expr.a) - eval_val(rho, expr.b)) != 0
    if op == "div":
        assert expr.a is not None and expr.b is not None
        den = eval_val(rho, expr.b)
        return (0 if den == 0 else eval_val(rho, expr.a) // den) != 0
    if op == "forall":
        assert expr.body is not None
        body = expr.body
        for k in range(dom_bound):

            def _pushed(idx: int, val: int = k, prev: Callable[[int], int] = rho) -> int:
                return val if idx == 0 else prev(idx - 1)

            if not eval_bool(alpha, _pushed, dom_bound, body):
                return False
        return True
    raise SchemaValidationError(f"Unknown ThmExpr op: {op!r}")


@dataclass(frozen=True, slots=True)
class DepPin:
    """Upstream dependency pin inside a FormalWeaver repository DAG."""

    upstream_id: int
    pinned_hash: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "upstream_id": self.upstream_id,
            "pinned_hash": u64_to_hex(self.pinned_hash),
        }

    @classmethod
    def from_dict(cls, data: Any) -> DepPin:
        if not isinstance(data, Mapping):
            raise SchemaValidationError("DepPin must be a JSON object")
        _check_exact_keys(data, {"upstream_id", "pinned_hash"}, "DepPin")
        raw_hash = data["pinned_hash"]
        pinned = (
            hex_to_u64(raw_hash)
            if isinstance(raw_hash, str)
            else _check_nonneg_int(raw_hash, "pinned_hash")
        )
        return cls(
            upstream_id=_check_nonneg_int(data["upstream_id"], "upstream_id"),
            pinned_hash=pinned & MASK64,
        )


@dataclass(frozen=True, slots=True)
class DeclNode:
    """Formal declaration node in a ``FormalWeaver`` translation DAG."""

    id: int
    status: DeclStatus
    deps: tuple[DepPin, ...]
    src_hash: int
    dst_hash: int
    compiled_ok: bool
    sorry_count: int
    name: str = ""

    def __post_init__(self) -> None:
        _check_nonneg_int(self.id, "id")
        if self.status not in ("pending", "frozen"):
            raise SchemaValidationError(f"Invalid DeclStatus: {self.status!r}")
        _check_nonneg_int(self.sorry_count, "sorry_count")


def merkle_node_hash(node: DeclNode) -> int:
    """Bit-exact mirror of Lean ``RepoDAGAlignment.merkleNodeHash``."""
    acc = mix2(
        TAG_DAG_NODE_BASE, node.id & MASK64, mix2(TAG_DAG_HASH_PAIR, node.src_hash, node.dst_hash)
    )
    for pin in node.deps:
        pin_h = mix2(TAG_DAG_DEP_PIN, pin.upstream_id & MASK64, pin.pinned_hash & MASK64)
        acc = mix2(TAG_DAG_DEP_FOLD, acc, pin_h)
    return acc


def check_node_aligned(node: DeclNode) -> bool:
    """Bit-exact mirror of Lean ``RepoDAGAlignment.checkNodeAlignedBool``."""
    return node.compiled_ok and node.sorry_count == 0 and node.dst_hash == node.src_hash


@dataclass(frozen=True, slots=True)
class LevelOrderedHashBatch:
    """Flat SoA level-ordered AST batch ready for ``pic_canonical_hash_batch_avx512``."""

    total_nodes: int
    level0_end: int
    interior_level_ends: tuple[int, ...]
    tags: list[int]
    op_a: list[int]
    op_b: list[int]
    root_slots: list[int]


def _sort_tag_triple(tag: SortTag) -> tuple[int, int, int]:
    kind = tag.kind
    if kind == "prop":
        return (TAG_SORT_PROP, 0, 0)
    if kind == "nat":
        return (TAG_SORT_NAT, 0, 0)
    if kind == "int":
        return (TAG_SORT_INT, 0, 0)
    if kind == "uint32":
        return (TAG_SORT_UINT32, 0, 0)
    if kind == "bool":
        return (TAG_SORT_BOOL, 0, 0)
    return (TAG_SORT_DEPFAMILY, tag.family_id & MASK64, tag.arg_bvar & MASK64)


def pack_exprs_level_ordered(
    exprs: Sequence[ThmExpr], *, dedup_nodes: bool = True
) -> LevelOrderedHashBatch:
    """Pack arbitrary ``ThmExpr`` ASTs into acyclic bottom-up level arrays for AVX-512 hashing.

    When ``dedup_nodes=True``, deduplicates identical subtrees per batch. Set
    ``dedup_nodes=False`` for worst-case uncollapsed throughput benchmarking.
    """
    level0_nodes: list[tuple[int, int, int]] = []
    level0_map: dict[tuple[int, int, int], int] = {}
    interior_levels: list[list[tuple[int, int, int]]] = []
    interior_maps: list[dict[tuple[int, int, int], int]] = []
    expr_cache: dict[ThmExpr, tuple[int, int]] = {}  # expr -> (level, local_idx)

    def add_level0(triple: tuple[int, int, int]) -> int:
        if dedup_nodes:
            idx = level0_map.get(triple)
            if idx is not None:
                return idx
            idx = len(level0_nodes)
            level0_map[triple] = idx
            level0_nodes.append(triple)
            return idx
        idx = len(level0_nodes)
        level0_nodes.append(triple)
        return idx

    def add_interior(lvl: int, key: tuple[int, int, int]) -> int:
        while len(interior_levels) < lvl:
            interior_levels.append([])
            interior_maps.append({})
        if dedup_nodes:
            lmap = interior_maps[lvl - 1]
            idx = lmap.get(key)
            if idx is not None:
                return idx
            idx = len(interior_levels[lvl - 1])
            lmap[key] = idx
            interior_levels[lvl - 1].append(key)
            return idx
        idx = len(interior_levels[lvl - 1])
        interior_levels[lvl - 1].append(key)
        return idx

    def visit(expr: ThmExpr) -> tuple[int, int]:
        if dedup_nodes:
            cached = expr_cache.get(expr)
            if cached is not None:
                return cached
        op = expr.op
        if op == "top":
            res = (0, add_level0((TAG_TOP, 0, 0)))
        elif op == "bot":
            res = (0, add_level0((TAG_BOT, 0, 0)))
        elif op == "bvar":
            res = (0, add_level0((TAG_BVAR, expr.idx & MASK64, 0)))
        elif op == "atom":
            res = (0, add_level0((TAG_ATOM, expr.atom_id & MASK64, 0)))
        elif op == "natLit":
            res = (0, add_level0((TAG_NATLIT, expr.val & MASK64, 0)))
        elif op == "neg":
            assert expr.a is not None
            la, ia = visit(expr.a)
            lvl = la + 1
            key = (TAG_NEG, (la << 32) | ia, (-1 << 32) | 1)
            res = (lvl, add_interior(lvl, key))
        elif op in _BINARY_TAGS:
            assert expr.a is not None and expr.b is not None
            la, ia = visit(expr.a)
            lb, ib = visit(expr.b)
            lvl = max(la, lb) + 1
            key = (_BINARY_TAGS[op], (la << 32) | ia, (lb << 32) | ib)
            res = (lvl, add_interior(lvl, key))
        elif op == "forall":
            assert expr.ty is not None and expr.body is not None
            it = add_level0(_sort_tag_triple(expr.ty))
            lb, ib = visit(expr.body)
            lvl = lb + 1
            key = (TAG_FORALL, (0 << 32) | it, (lb << 32) | ib)
            res = (lvl, add_interior(lvl, key))
        else:
            raise SchemaValidationError(f"Unknown ThmExpr op: {op!r}")
        if dedup_nodes:
            expr_cache[expr] = res
        return res

    root_coords = [visit(e) for e in exprs]

    # Flatten levels into contiguous slot indices (slots 0 and 1 are sentinels)
    level_starts: list[int] = [2]
    level0_end = 2 + len(level0_nodes)
    cur = level0_end
    interior_ends: list[int] = []
    for nodes in interior_levels:
        level_starts.append(cur)
        cur += len(nodes)
        interior_ends.append(cur)
    total_nodes = cur

    tags: list[int] = [0, 0]
    op_a: list[int] = [0, 0]
    op_b: list[int] = [0, 0]
    for t, a, b in level0_nodes:
        tags.append(t)
        op_a.append(a)
        op_b.append(b)

    def resolve_ref(packed: int) -> int:
        lvl = packed >> 32
        local = packed & 0xFFFFFFFF
        if lvl < 0:
            return local
        return level_starts[lvl] + local

    for nodes in interior_levels:
        for t, pa, pb in nodes:
            tags.append(t)
            op_a.append(resolve_ref(pa))
            op_b.append(resolve_ref(pb))

    root_slots = [level_starts[lvl] + local for lvl, local in root_coords]
    return LevelOrderedHashBatch(
        total_nodes=total_nodes,
        level0_end=level0_end,
        interior_level_ends=tuple(interior_ends),
        tags=tags,
        op_a=op_a,
        op_b=op_b,
        root_slots=root_slots,
    )
