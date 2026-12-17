#!/usr/bin/env python3
"""ProofIndexCert v1.0.0 — Z3 Symbolic Proof & Anti-Vacuity Suite (PI1-PI4 & BUG1a-BUG4).

Strictly fail-closed on z3.unknown. Every positive law requires BOTH:
  1. SAT(H) anti-vacuity inhabitation witness (Law PI4), AND
  2. UNSAT(H & ~Claim) universal refutation of the negation.
Every refuted bug (BUG1a-BUG4) produces a concrete SAT counterexample witness (or UNSAT
anti-vacuity trap caught fail-closed for BUG4).
"""

from __future__ import annotations

import json
import sys
from dataclasses import asdict, dataclass
from typing import Any

import z3


class SolverFailClosedError(RuntimeError):
    """Raised when Z3 returns unknown or violates an expected SAT/UNSAT obligation."""


@dataclass(frozen=True)
class Z3CheckResult:
    check_id: str
    law: str
    kind: str
    status: str
    passed: bool
    witness: dict[str, Any]


def _must_check(solver: z3.Solver, check_id: str, timeout_ms: int = 5000) -> z3.CheckSatResult:
    solver.set("timeout", timeout_ms)
    res = solver.check()
    if res == z3.unknown:
        raise SolverFailClosedError(
            f"{check_id}: Z3 returned unknown (reason={solver.reason_unknown()}); failing closed."
        )
    return res


def _verify_law(
    check_id: str,
    law: str,
    hypotheses: list[z3.BoolRef],
    claim: z3.BoolRef,
) -> Z3CheckResult:
    """Verify PI4-guarded law: SAT(H) anti-vacuity AND UNSAT(H & ~claim)."""
    s_hab = z3.Solver()
    for h in hypotheses:
        s_hab.add(h)
    res_hab = _must_check(s_hab, f"{check_id}:anti_vacuity")
    if res_hab != z3.sat:
        return Z3CheckResult(
            check_id=check_id,
            law=law,
            kind="law_guarded",
            status=f"vacuous_hypotheses({res_hab})",
            passed=False,
            witness={},
        )
    hab_model = s_hab.model()
    hab_witness = {str(d): str(hab_model[d]) for d in hab_model.decls()}

    s_neg = z3.Solver()
    for h in hypotheses:
        s_neg.add(h)
    s_neg.add(z3.Not(claim))
    res_neg = _must_check(s_neg, f"{check_id}:negation")
    if res_neg != z3.unsat:
        cex = s_neg.model()
        return Z3CheckResult(
            check_id=check_id,
            law=law,
            kind="law_guarded",
            status=f"counterexample_found({res_neg})",
            passed=False,
            witness={str(d): str(cex[d]) for d in cex.decls()},
        )
    return Z3CheckResult(
        check_id=check_id,
        law=law,
        kind="law_guarded",
        status="SAT_H_AND_UNSAT_NEG",
        passed=True,
        witness={"anti_vacuity_model": hab_witness},
    )


def _verify_bug_witness(
    check_id: str,
    law: str,
    constraints: list[z3.BoolRef],
) -> Z3CheckResult:
    """Verify a refuted failure mode admits a concrete SAT counterexample witness."""
    s = z3.Solver()
    for c in constraints:
        s.add(c)
    res = _must_check(s, check_id)
    if res != z3.sat:
        return Z3CheckResult(
            check_id=check_id,
            law=law,
            kind="bug_witness",
            status=f"expected_sat_got_{res}",
            passed=False,
            witness={},
        )
    m = s.model()
    witness = {str(d): str(m[d]) for d in m.decls()}
    return Z3CheckResult(
        check_id=check_id,
        law=law,
        kind="bug_witness",
        status="SAT_COUNTEREXAMPLE",
        passed=True,
        witness=witness,
    )


def run_all_z3_checks() -> dict[str, Any]:
    results: list[Z3CheckResult] = []

    # ------------------------------------------------------------------
    # PI1: Modulo-Rewrite & Dependent-Safe Binder Hashing
    # ------------------------------------------------------------------
    p, q, r = z3.Bools("P Q R")
    a, b = z3.Ints("a b")
    # PI1a: currying, And/Or/Eq commutativity
    pi1a_claim = z3.And(
        z3.Implies(z3.And(p, q), r) == z3.Implies(p, z3.Implies(q, r)),
        z3.And(p, q) == z3.And(q, p),
        z3.Or(p, q) == z3.Or(q, p),
        (a == b) == (b == a),
    )
    results.append(_verify_law("PI1a_rewrite_equiv", "PI1", [z3.BoolVal(True)], pi1a_claim))

    # PI1b: Independent binder swap (dep_y_on_x = False permits pos_y < pos_x safely)
    dep_y_on_x = z3.Bool("dep_y_on_x")
    pos_x, pos_y = z3.Ints("pos_x pos_y")
    valid_order = z3.Implies(dep_y_on_x, pos_x < pos_y)
    results.append(
        _verify_law(
            "PI1b_indep_binder_swap_safe",
            "PI1",
            [z3.Not(dep_y_on_x), pos_y == 0, pos_x == 1],
            valid_order,
        )
    )

    # BUG1a: Dependent swap pos_y=0 < pos_x=1 breaks dep_y_on_x
    results.append(
        _verify_bug_witness(
            "BUG1a_dependent_binder_swap",
            "BUG1a",
            [dep_y_on_x, pos_y == 0, pos_x == 1, z3.Not(valid_order)],
        )
    )

    # BUG1b: Non-commutative implication (P -> Q) != (Q -> P) and subtraction a - b != b - a
    p_b, q_b = z3.Bools("P_b Q_b")
    na_b, nb_b = z3.Ints("a_b b_b")
    results.append(
        _verify_bug_witness(
            "BUG1b_noncomm_imp_and_sub",
            "BUG1b",
            [
                z3.Not(p_b),
                q_b,
                z3.Implies(p_b, q_b) != z3.Implies(q_b, p_b),
                na_b == 0,
                nb_b == 1,
                (na_b - nb_b) != (nb_b - na_b),
            ],
        )
    )

    # ------------------------------------------------------------------
    # PI2: Smtlink-3 Rewrite-Driven Typed SMT-LIB Lowering
    # ------------------------------------------------------------------
    na, nb = z3.Ints("na nb")
    sub_nat = z3.If(na >= nb, na - nb, z3.IntVal(0))
    results.append(
        _verify_law(
            "PI2a_guarded_nat_sub_lower",
            "PI2",
            [na >= 0, nb >= 0, na >= nb],
            sub_nat + nb == na,
        )
    )

    # PI2b: Guarded UInt32 addition lowering in QF_BV (32-bit vs 64-bit exact)
    bx, by = z3.BitVecs("bx by", 32)
    bx64 = z3.ZeroExt(32, bx)
    by64 = z3.ZeroExt(32, by)
    sum32 = bx + by
    sum64 = bx64 + by64
    u32_no_wrap = z3.ULT(sum64, z3.BitVecVal(1 << 32, 64))
    results.append(
        _verify_law(
            "PI2b_guarded_uint32_add_lower",
            "PI2",
            [u32_no_wrap],
            z3.And(z3.ZeroExt(32, sum32) == sum64, z3.UGE(sum32, bx)),
        )
    )

    # PI2c: Guarded integer division cancellation
    da, db = z3.Ints("da db")
    results.append(
        _verify_law(
            "PI2c_guarded_div_lower",
            "PI2",
            [da >= 0, db > 0, da % db == 0],
            (da / db) * db == da,
        )
    )

    # BUG2a: Dropped Nat truncation guard falsifies at na=0, nb=1
    results.append(
        _verify_bug_witness(
            "BUG2a_dropped_nat_truncation",
            "BUG2a",
            [na == 0, nb == 1, sub_nat + nb != na],
        )
    )

    # BUG2b: Dropped UInt32 wraparound guard falsifies at bx=1, by=4294967295
    results.append(
        _verify_bug_witness(
            "BUG2b_dropped_uint32_wraparound",
            "BUG2b",
            [
                bx == z3.BitVecVal(1, 32),
                by == z3.BitVecVal(4294967295, 32),
                z3.ZeroExt(32, sum32) != sum64,
                z3.ULT(sum32, bx),
            ],
        )
    )

    # BUG2c: Dropped division-by-zero guard falsifies at da=1, db=0 (lean total div 1/0 = 0)
    lean_div = z3.If(db == 0, z3.IntVal(0), da / db)
    results.append(
        _verify_bug_witness(
            "BUG2c_dropped_div_zero",
            "BUG2c",
            [da == 1, db == 0, lean_div * db != da],
        )
    )

    # ------------------------------------------------------------------
    # PI3: FormalWeaver Frozen-Upstream DAG & Spec-Hash Alignment
    # ------------------------------------------------------------------
    rank_u, rank_v = z3.Ints("rank_u rank_v")
    hu0, hu1 = z3.Ints("hu0 hu1")
    src_h, dst_h = z3.Ints("src_h dst_h")
    u_frozen, compiled_ok = z3.Bools("u_frozen compiled_ok")
    sorry_cnt = z3.Int("sorry_cnt")
    results.append(
        _verify_law(
            "PI3_formalweaver_dag_alignment",
            "PI3",
            [
                rank_u < rank_v,
                u_frozen,
                hu0 == hu1,
                compiled_ok,
                sorry_cnt == 0,
                dst_h == src_h,
            ],
            z3.And(rank_u != rank_v, hu0 == hu1, dst_h == src_h, sorry_cnt == 0),
        )
    )

    # BUG3a: Vacuous spec-weakening False -> (P /\ Q) compiles yet diverges at P=False, Q=False
    pw, qw = z3.Bools("P_w Q_w")
    results.append(
        _verify_bug_witness(
            "BUG3a_spec_weakening_false_imp",
            "BUG3a",
            [
                z3.Not(pw),
                z3.Not(qw),
                z3.Implies(z3.BoolVal(False), z3.And(pw, qw)) != z3.And(pw, qw),
            ],
        )
    )

    # BUG3a2: Conjunction dropping P /\ Q -> P diverges at P=True, Q=False
    results.append(
        _verify_bug_witness(
            "BUG3a_conjunction_drop",
            "BUG3a",
            [pw, z3.Not(qw), pw != z3.And(pw, qw)],
        )
    )

    # BUG3b: Unfrozen upstream hash drift hu0=101 != hu1=202
    results.append(
        _verify_bug_witness(
            "BUG3b_upstream_hash_drift",
            "BUG3b",
            [hu0 == 101, hu1 == 202, hu0 != hu1],
        )
    )

    # PI3 cyclic DAG impossibility: 2-cycle rank_u < rank_v /\ rank_v < rank_u is UNSAT
    s_cyc = z3.Solver()
    s_cyc.add(rank_u < rank_v, rank_v < rank_u)
    cyc_res = _must_check(s_cyc, "PI3_cyclic_dag_unsat")
    results.append(
        Z3CheckResult(
            check_id="PI3_cyclic_dag_unsat",
            law="PI3",
            kind="impossibility_unsat",
            status=str(cyc_res),
            passed=(cyc_res == z3.unsat),
            witness={"cycle": "(u -> v -> u) has no strict topological rank"},
        )
    )

    # ------------------------------------------------------------------
    # PI4 & BUG4: Mandatory SAT(H) Anti-Vacuity Gate
    # ------------------------------------------------------------------
    x = z3.Int("x")
    contra_h = z3.And(x > 5, x < 3)
    # Show unguarded UNSAT(contra_h & ~False) spuriously succeeds:
    s_spurious = z3.Solver()
    s_spurious.add(contra_h, z3.Not(z3.BoolVal(False)))
    res_spurious = _must_check(s_spurious, "BUG4_spurious_unsat")
    # Show mandatory anti-vacuity gate SAT(contra_h) returns UNSAT (catching BUG4 fail-closed!):
    s_gate = z3.Solver()
    s_gate.add(contra_h)
    res_gate = _must_check(s_gate, "BUG4_anti_vacuity_gate")
    results.append(
        Z3CheckResult(
            check_id="BUG4_vacuous_unsat_caught",
            law="PI4/BUG4",
            kind="anti_vacuity_trap",
            status=f"spurious_neg={res_spurious},anti_vacuity_gate={res_gate}",
            passed=(res_spurious == z3.unsat and res_gate == z3.unsat),
            witness={
                "contradictory_hyp": "x > 5 /\\ x < 3",
                "spurious_unsat_without_gate": True,
                "blocked_by_pi4_gate": True,
            },
        )
    )

    total = len(results)
    passed = sum(1 for item in results if item.passed)
    return {
        "schema_version": "proofindexcert-z3-v1",
        "z3_version": z3.get_version_string(),
        "total_checks": total,
        "passed_checks": passed,
        "all_passed": passed == total,
        "unknown_accepts": 0,
        "checks": [asdict(item) for item in results],
    }


def main() -> int:
    report = run_all_z3_checks()
    print(json.dumps(report, indent=2))
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
