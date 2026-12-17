"""Tests for Smtlink-3 guarded lowering (PI2), FormalWeaver DAGs (PI3) & anti-vacuity (PI4)."""

from __future__ import annotations

import pytest

from proofindexcert.canonicalizer import canonical_hash
from proofindexcert.ir import (
    DeclNode,
    SmtGuardViolationError,
    SpecAlignmentError,
    ThmExpr,
    VacuousProofError,
)
from proofindexcert.repo_dag import build_flocq_float_dag_fixture, verify_repo_dag
from proofindexcert.shim import compile_to_smtlib_certified, verify_repo_translation_dag
from proofindexcert.smtlink_compiler import SmtTerm


def test_smtlink3_guarded_obligations_pass_with_anti_vacuity() -> None:
    """Guarded Nat subtraction, UInt32 addition & Nat division pass PI2 + PI4."""
    a, b = SmtTerm.var("a", "Nat"), SmtTerm.var("b", "Nat")
    res_nat = compile_to_smtlib_certified(
        variables={"a": "Nat", "b": "Nat"},
        hypotheses=[SmtTerm.ge(a, b)],
        goal=SmtTerm.eq(SmtTerm.add(SmtTerm.sub(a, b), b), a),
    )
    assert res_nat.status == "CERTIFIED_VALID"
    assert res_nat.anti_vacuity_sat is True
    assert res_nat.guards_discharged is True
    assert "(set-logic QF_LIA)" in res_nat.smtlib2

    x, y = SmtTerm.var("x", "UInt32"), SmtTerm.var("y", "UInt32")
    res_u32 = compile_to_smtlib_certified(
        variables={"x": "UInt32", "y": "UInt32"},
        hypotheses=[
            SmtTerm.lt(
                SmtTerm.add(SmtTerm.to_int(x), SmtTerm.to_int(y)),
                SmtTerm.const(1 << 32, "Int"),
            )
        ],
        goal=SmtTerm.ge(SmtTerm.add(x, y), x),
    )
    assert res_u32.status == "CERTIFIED_VALID"
    assert res_u32.anti_vacuity_sat is True
    assert res_u32.guards_discharged is True


def test_smtlink3_unguarded_and_vacuous_fail_closed() -> None:
    """BUG2a, BUG2b, BUG2c, and BUG4 must all raise explicit fail-closed exceptions."""
    a, b = SmtTerm.var("a", "Nat"), SmtTerm.var("b", "Nat")
    with pytest.raises(SmtGuardViolationError):
        compile_to_smtlib_certified(
            variables={"a": "Nat", "b": "Nat"},
            hypotheses=[],
            goal=SmtTerm.eq(SmtTerm.add(SmtTerm.sub(a, b), b), a),
        )

    x, y = SmtTerm.var("x", "UInt32"), SmtTerm.var("y", "UInt32")
    with pytest.raises(SmtGuardViolationError):
        compile_to_smtlib_certified(
            variables={"x": "UInt32", "y": "UInt32"},
            hypotheses=[],
            goal=SmtTerm.ge(SmtTerm.add(x, y), x),
        )

    with pytest.raises(SmtGuardViolationError):
        compile_to_smtlib_certified(
            variables={"a": "Nat", "b": "Nat"},
            hypotheses=[],
            goal=SmtTerm.eq(SmtTerm.mul(SmtTerm.div(a, b), b), a),
        )

    xi = SmtTerm.var("x", "Int")
    with pytest.raises(VacuousProofError):
        compile_to_smtlib_certified(
            variables={"x": "Int"},
            hypotheses=[
                SmtTerm.gt(xi, SmtTerm.const(5, "Int")),
                SmtTerm.lt(xi, SmtTerm.const(3, "Int")),
            ],
            goal=SmtTerm.const(False, "Bool"),
        )


def test_formalweaver_flocq_dag_clean_and_fault_injections() -> None:
    """Flocq 6-lemma DAG passes cleanly and rejects BUG3a, BUG3b, and cycles."""
    clean = build_flocq_float_dag_fixture()
    rep = verify_repo_translation_dag(clean, fail_closed=True)
    assert rep.passed is True
    assert rep.is_acyclic is True
    assert rep.all_upstreams_frozen_matched is True
    assert rep.all_semantically_aligned is True
    assert rep.topo_ranks[0] < rep.topo_ranks[1] < rep.topo_ranks[5]

    with pytest.raises(SpecAlignmentError):
        verify_repo_translation_dag(
            build_flocq_float_dag_fixture(inject_spec_weakening=True), fail_closed=True
        )

    with pytest.raises(SpecAlignmentError):
        verify_repo_translation_dag(
            build_flocq_float_dag_fixture(inject_upstream_drift=True), fail_closed=True
        )

    with pytest.raises(SpecAlignmentError):
        verify_repo_translation_dag(
            build_flocq_float_dag_fixture(inject_cycle=True), fail_closed=True
        )

    # Compilation cleanly separated from alignment
    weak_only = [
        DeclNode(
            0,
            "pending",
            (),
            canonical_hash(ThmExpr.and_e(ThmExpr.atom(0), ThmExpr.atom(1))),
            canonical_hash(ThmExpr.imp_e(ThmExpr.bot(), ThmExpr.atom(0))),
            True,
            0,
            name="WeakenedCompiled",
        )
    ]
    sep = verify_repo_dag(weak_only, fail_closed=False)
    assert sep.all_compiled_clean is True
    assert sep.all_semantically_aligned is False
    assert sep.passed is False
