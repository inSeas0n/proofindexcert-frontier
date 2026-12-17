"""Tests for PI1 canonicalizer, Lean emitter, native AVX-512/scalar bridge & 3-way parity."""

from __future__ import annotations

import ctypes
import hashlib

import pytest

from proofindexcert.canonicalizer import (
    assert_commutative_op,
    assert_dependent_swap_safe,
    canonical_hash,
    canonicalize,
    parse_lean_theorem_signature,
)
from proofindexcert.ir import (
    DependentSwapError,
    NamedThmExpr,
    NonCommutativeMergeError,
    ProofIndexCertError,
    ScopeCaptureError,
    SortTag,
    ThmExpr,
    eval_bool,
    hash_expr,
    pack_exprs_level_ordered,
    to_debruijn,
)
from proofindexcert.lean_emitter import (
    emit_dag_alignment_certificate_lean,
    emit_equivalence_certificate_lean,
)
from proofindexcert.native_bridge import NativeBridge
from proofindexcert.repo_dag import build_flocq_float_dag_fixture
from proofindexcert.shim import canonical_theorem_hash, ci_linter_gate, find_duplicate_theorems
from proofindexcert.verify import verify_golden_vectors_3way


def test_three_way_golden_parity() -> None:
    """Lean 4.37.0 golden_vectors.json <-> Python <-> C++20/AVX-512 must match with 0 drift."""
    bridge = NativeBridge(require_native=False)
    rep = verify_golden_vectors_3way(bridge=bridge, require_native=bridge.is_loaded)
    assert rep.passed is True
    assert rep.sha256_verified is True
    assert rep.pair_cases_checked == 15
    assert rep.dag_nodes_checked == 4
    assert rep.mismatches == ()


def test_pi1_equivalence_and_semantics_preservation() -> None:
    """Currying, premise permutation, independent binder swap & commutative ops preserve hash."""
    lhs = ThmExpr.forall_e(
        SortTag.uint32(),
        ThmExpr.forall_e(
            SortTag.nat(),
            ThmExpr.imp_e(
                ThmExpr.and_e(ThmExpr.atom(1), ThmExpr.atom(0)),
                ThmExpr.eq_e(ThmExpr.add_e(ThmExpr.bvar(1), ThmExpr.bvar(0)), ThmExpr.nat_lit(5)),
            ),
        ),
    )
    rhs = ThmExpr.forall_e(
        SortTag.nat(),
        ThmExpr.forall_e(
            SortTag.uint32(),
            ThmExpr.imp_e(
                ThmExpr.atom(0),
                ThmExpr.imp_e(
                    ThmExpr.atom(1),
                    ThmExpr.eq_e(
                        ThmExpr.nat_lit(5), ThmExpr.add_e(ThmExpr.bvar(1), ThmExpr.bvar(0))
                    ),
                ),
            ),
        ),
    )
    assert hash_expr(lhs) != hash_expr(rhs)
    h1, c1 = canonical_theorem_hash(lhs, require_closed=True)
    h2, c2 = canonical_theorem_hash(rhs, require_closed=True)
    assert h1 == h2
    assert c1 == c2

    # Finite denotational equivalence check
    for mask in range(4):

        def alpha(i: int, m: int = mask) -> bool:
            return bool((m >> i) & 1)

        assert eval_bool(alpha, lambda _: 0, 4, lhs) == eval_bool(alpha, lambda _: 0, 4, rhs)
        assert eval_bool(alpha, lambda _: 0, 4, lhs) == eval_bool(alpha, lambda _: 0, 4, c1)


def test_pi1_bug1a_and_bug1b_guards() -> None:
    """Dependent binder swap (BUG1a) and non-commutative op merge (BUG1b) fail closed."""
    with pytest.raises(DependentSwapError):
        assert_dependent_swap_safe(SortTag.nat(), SortTag.dep_family(0, 0))
    for op in ("imp", "sub", "div"):
        with pytest.raises(NonCommutativeMergeError):
            assert_commutative_op(op)

    # Alpha-renaming works, unbound variable fails closed with ScopeCaptureError
    good = to_debruijn(
        NamedThmExpr.forall_e(
            "x", SortTag.nat(), NamedThmExpr("eq", a=NamedThmExpr.var("x"), b=NamedThmExpr.var("x"))
        )
    )
    assert canonicalize(good) == ThmExpr.forall_e(
        SortTag.nat(), ThmExpr.eq_e(ThmExpr.bvar(0), ThmExpr.bvar(0))
    )
    with pytest.raises(ScopeCaptureError):
        to_debruijn(NamedThmExpr.var("unbound_var"))


def test_native_bridge_parity_and_bounds_rejection() -> None:
    """Verify native AVX-512 vs C++ scalar vs Python parity and cyclic-batch rejection."""
    bridge = NativeBridge(require_native=False)
    exprs = [
        ThmExpr.top(),
        ThmExpr.bot(),
        ThmExpr.neg(ThmExpr.atom(7)),
        ThmExpr.and_e(ThmExpr.atom(1), ThmExpr.atom(2)),
        ThmExpr.forall_e(
            SortTag.dep_family(3, 0),
            ThmExpr.eq_e(ThmExpr.add_e(ThmExpr.bvar(0), ThmExpr.nat_lit(4)), ThmExpr.nat_lit(9)),
        ),
    ]
    h_py = bridge.hash_expr_batch(exprs, backend="python")
    h_avx = bridge.hash_expr_batch(exprs, backend="avx512")
    h_sca = bridge.hash_expr_batch(exprs, backend="scalar")
    assert h_avx == h_py == h_sca

    # SHA-256 NIST vectors
    assert bridge.sha256_hex(b"") == hashlib.sha256(b"").hexdigest()
    assert bridge.sha256_hex(b"abc") == hashlib.sha256(b"abc").hexdigest()

    # Dedup parity including edge hash == 0 (all semantic fields bit-exact; probes may improve)
    edge_hashes = [0, 0, h_py[0], h_py[1], h_py[0], 0xFFFFFFFFFFFFFFFF]
    d_py = bridge.dedup_hashes(edge_hashes, backend="python")
    d_avx = bridge.dedup_hashes(edge_hashes, backend="avx512")
    d_sca = bridge.dedup_hashes(edge_hashes, backend="scalar")
    for a_res, b_res in ((d_avx, d_py), (d_sca, d_py)):
        assert a_res.total_count == b_res.total_count
        assert a_res.unique_count == b_res.unique_count
        assert a_res.duplicate_clusters == b_res.duplicate_clusters
        assert a_res.duplicate_theorems == b_res.duplicate_theorems
        assert a_res.max_cluster_size == b_res.max_cluster_size
        assert a_res.bucket_digest == b_res.bucket_digest
        assert a_res.cluster_ids == b_res.cluster_ids
    assert d_avx.hash_probes <= d_sca.hash_probes

    # Reject out-of-bounds / cyclic interior child slot on native DLL if loaded
    if bridge.is_loaded:
        batch = pack_exprs_level_ordered(exprs, dedup_nodes=False)
        bufs = bridge.prepare_batch_buffers(batch)
        # Corrupt first interior node's op_a to point to itself (violates op_a < level_start)
        op_a_arr = bufs["op_a"]
        assert isinstance(op_a_arr, ctypes.Array)
        op_a_arr[batch.level0_end] = batch.level0_end
        with pytest.raises(ProofIndexCertError):
            bridge.run_prepared_hash_batch(bufs, backend="avx512")
        with pytest.raises(ProofIndexCertError):
            bridge.run_prepared_hash_batch(bufs, backend="scalar")


def test_lean_emitter_and_ci_linter_gate() -> None:
    """Verify Pure-Init Lean certificate emitter and CI linter duplicate/DAG gates."""
    a = ThmExpr.and_e(ThmExpr.atom(0), ThmExpr.atom(1))
    b = ThmExpr.and_e(ThmExpr.atom(1), ThmExpr.atom(0))
    lean_eq = emit_equivalence_certificate_lean("demo_comm", a, b)
    assert "canonicalize demo_comm_lhs = canonicalize demo_comm_rhs := rfl" in lean_eq

    flocq = build_flocq_float_dag_fixture()
    lean_dag = emit_dag_alignment_certificate_lean("flocq", flocq)
    assert "checkNodeAlignedBool flocq_node_5 = true := rfl" in lean_dag

    dup_rep = find_duplicate_theorems({"t1": a, "t2": b})
    assert len(dup_rep.duplicate_clusters) == 1
    with pytest.raises(ProofIndexCertError):
        ci_linter_gate({"t1": a, "t2": b}, allow_duplicates=False)

    ok_res = ci_linter_gate({"t1": a}, dag_nodes=flocq, allow_duplicates=False)
    assert ok_res["passed"] is True

    # Lean signature parser equivalence check
    p1 = parse_lean_theorem_signature("f1", "(a : Nat) (b : Bool)", "a = b")
    p2 = parse_lean_theorem_signature("f2", "(b : Bool) (a : Nat)", "b = a")
    assert canonical_hash(p1.expr) == canonical_hash(p2.expr)
