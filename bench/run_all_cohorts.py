"""ProofIndexCert v1.0.0 — Three-Cohort 0 B-GPU Benchmark & Red-Team Suite.

Generates ``artifacts/phase1_report.json`` covering:
  - Cohort A: 100% 3-way Lean 4.37.0 <-> Python/Z3 <-> C++20/AVX-512 parity + 24/24 structured
              modulo-rewrite, Smtlink-3, and FormalWeaver suites.
  - Cohort B: Strictly read-only Channel-1 audit (>= 10 Constellation Lean repos, bounded
              mathlib4/Mathlib sample >= 50 files, Hippo ?mode=ro&immutable=1 shelves) +
              quiescent 200,000-theorem AVX-512 vs C++ Scalar vs Python microbenchmark
              with n_boot >= 5,000 paired cluster-bootstrap 95% CIs and 0 mismatches.
  - Cohort C: 12/12 adversarial fail-closed red-team attacks (ATK-01..ATK-12).
"""

from __future__ import annotations

import json
import os
import platform
import random
import statistics
import sys
import tempfile
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

import z3

from proofindexcert.canonicalizer import (
    assert_commutative_op,
    assert_dependent_swap_safe,
    canonical_hash,
)
from proofindexcert.channel1_audit import run_channel1_audit
from proofindexcert.ir import (
    DeclNode,
    DependentSwapError,
    DepPin,
    NamedThmExpr,
    NonCommutativeMergeError,
    SchemaValidationError,
    ScopeCaptureError,
    SmtGuardViolationError,
    SolverUnknownError,
    SortTag,
    SpecAlignmentError,
    ThmExpr,
    VacuousProofError,
    hash_expr,
    pack_exprs_level_ordered,
    to_debruijn,
    u64_to_hex,
)
from proofindexcert.native_bridge import NativeBridge
from proofindexcert.repo_dag import build_flocq_float_dag_fixture, verify_repo_dag
from proofindexcert.shim import (
    canonical_theorem_hash,
    compile_to_smtlib_certified,
    find_duplicate_theorems,
    verify_repo_translation_dag,
)
from proofindexcert.smtlink_compiler import SmtTerm, _strict_check
from proofindexcert.verify import default_golden_vectors_path, verify_golden_vectors_3way

REPO_ROOT = Path(__file__).resolve().parents[1]
REPORT_PATH = REPO_ROOT / "artifacts" / "phase1_report.json"


def _paired_bootstrap_speedup_ci(
    baseline_ms: list[float],
    accelerated_ms: list[float],
    *,
    n_boot: int = 5000,
    seed: int = 20261217,
) -> dict[str, Any]:
    """Compute paired cluster-bootstrap 95% CI on median speedup (baseline / accelerated)."""
    n = len(baseline_ms)
    assert n == len(accelerated_ms) and n > 0
    rng = random.Random(seed)
    ratios: list[float] = []
    for _ in range(n_boot):
        idxs = [rng.randrange(n) for _ in range(n)]
        b_med = statistics.median(baseline_ms[i] for i in idxs)
        a_med = statistics.median(accelerated_ms[i] for i in idxs)
        ratios.append(b_med / a_med if a_med > 0.0 else 0.0)
    ratios.sort()
    lo = ratios[int(0.025 * n_boot)]
    hi = ratios[int(0.975 * n_boot)]
    point = statistics.median(baseline_ms) / statistics.median(accelerated_ms)
    return {
        "n_sweeps": n,
        "n_boot": n_boot,
        "median_speedup": round(point, 4),
        "ci95_low": round(lo, 4),
        "ci95_high": round(hi, 4),
    }


def run_cohort_a(bridge: NativeBridge) -> dict[str, Any]:
    """Cohort A: 3-way golden parity + 24/24 structured suites (12 PI1 + 6 PI2 + 6 PI3)."""
    parity = verify_golden_vectors_3way(bridge=bridge, require_native=True)

    # 12 Modulo-Rewrite Duplicate Detection & False-Positive Guard Suites (A01..A12)
    pi1_suites: list[dict[str, Any]] = []
    equiv_pairs: list[tuple[str, ThmExpr, ThmExpr]] = [
        (
            "A01_curry_uncurry",
            ThmExpr.imp_e(ThmExpr.and_e(ThmExpr.atom(0), ThmExpr.atom(1)), ThmExpr.atom(2)),
            ThmExpr.imp_e(ThmExpr.atom(0), ThmExpr.imp_e(ThmExpr.atom(1), ThmExpr.atom(2))),
        ),
        (
            "A02_premise_permutation_3",
            ThmExpr.imp_e(
                ThmExpr.and_e(ThmExpr.atom(2), ThmExpr.and_e(ThmExpr.atom(0), ThmExpr.atom(1))),
                ThmExpr.atom(9),
            ),
            ThmExpr.imp_e(
                ThmExpr.atom(1),
                ThmExpr.imp_e(ThmExpr.atom(2), ThmExpr.imp_e(ThmExpr.atom(0), ThmExpr.atom(9))),
            ),
        ),
        (
            "A03_indep_binder_swap_2",
            ThmExpr.forall_e(
                SortTag.nat(),
                ThmExpr.forall_e(SortTag.bool_(), ThmExpr.eq_e(ThmExpr.bvar(1), ThmExpr.bvar(0))),
            ),
            ThmExpr.forall_e(
                SortTag.bool_(),
                ThmExpr.forall_e(SortTag.nat(), ThmExpr.eq_e(ThmExpr.bvar(0), ThmExpr.bvar(1))),
            ),
        ),
        (
            "A04_indep_binder_perm_3",
            ThmExpr.forall_e(
                SortTag.uint32(),
                ThmExpr.forall_e(
                    SortTag.nat(),
                    ThmExpr.forall_e(
                        SortTag.bool_(),
                        ThmExpr.eq_e(
                            ThmExpr.add_e(ThmExpr.bvar(2), ThmExpr.bvar(1)), ThmExpr.bvar(0)
                        ),
                    ),
                ),
            ),
            ThmExpr.forall_e(
                SortTag.bool_(),
                ThmExpr.forall_e(
                    SortTag.uint32(),
                    ThmExpr.forall_e(
                        SortTag.nat(),
                        ThmExpr.eq_e(
                            ThmExpr.add_e(ThmExpr.bvar(0), ThmExpr.bvar(1)), ThmExpr.bvar(2)
                        ),
                    ),
                ),
            ),
        ),
        (
            "A05_same_sort_binder_tiebreak",
            ThmExpr.forall_e(
                SortTag.nat(),
                ThmExpr.forall_e(
                    SortTag.nat(),
                    ThmExpr.eq_e(
                        ThmExpr.sub_e(ThmExpr.bvar(1), ThmExpr.bvar(0)), ThmExpr.nat_lit(0)
                    ),
                ),
            ),
            ThmExpr.forall_e(
                SortTag.nat(),
                ThmExpr.forall_e(
                    SortTag.nat(),
                    ThmExpr.eq_e(
                        ThmExpr.sub_e(ThmExpr.bvar(0), ThmExpr.bvar(1)), ThmExpr.nat_lit(0)
                    ),
                ),
            ),
        ),
        (
            "A06_comm_and_or_eq_add",
            ThmExpr.and_e(
                ThmExpr.or_e(ThmExpr.atom(4), ThmExpr.atom(1)),
                ThmExpr.eq_e(
                    ThmExpr.add_e(ThmExpr.nat_lit(8), ThmExpr.nat_lit(3)), ThmExpr.nat_lit(11)
                ),
            ),
            ThmExpr.and_e(
                ThmExpr.eq_e(
                    ThmExpr.nat_lit(11), ThmExpr.add_e(ThmExpr.nat_lit(3), ThmExpr.nat_lit(8))
                ),
                ThmExpr.or_e(ThmExpr.atom(1), ThmExpr.atom(4)),
            ),
        ),
        (
            "A07_combined_binder_curry_comm",
            ThmExpr.forall_e(
                SortTag.int_(),
                ThmExpr.forall_e(
                    SortTag.nat(),
                    ThmExpr.imp_e(
                        ThmExpr.and_e(
                            ThmExpr.eq_e(ThmExpr.bvar(1), ThmExpr.nat_lit(0)), ThmExpr.atom(5)
                        ),
                        ThmExpr.eq_e(ThmExpr.bvar(0), ThmExpr.nat_lit(1)),
                    ),
                ),
            ),
            ThmExpr.forall_e(
                SortTag.nat(),
                ThmExpr.forall_e(
                    SortTag.int_(),
                    ThmExpr.imp_e(
                        ThmExpr.atom(5),
                        ThmExpr.imp_e(
                            ThmExpr.eq_e(ThmExpr.nat_lit(0), ThmExpr.bvar(0)),
                            ThmExpr.eq_e(ThmExpr.nat_lit(1), ThmExpr.bvar(1)),
                        ),
                    ),
                ),
            ),
        ),
        (
            "A08_alpha_renaming_debruijn",
            to_debruijn(
                NamedThmExpr.forall_e(
                    "alpha_x",
                    SortTag.nat(),
                    NamedThmExpr(
                        "eq",
                        a=NamedThmExpr.var("alpha_x"),
                        b=NamedThmExpr.var("alpha_x"),
                    ),
                )
            ),
            to_debruijn(
                NamedThmExpr.forall_e(
                    "beta_y",
                    SortTag.nat(),
                    NamedThmExpr(
                        "eq",
                        a=NamedThmExpr.var("beta_y"),
                        b=NamedThmExpr.var("beta_y"),
                    ),
                )
            ),
        ),
    ]

    syntactic_misses = 0
    for sid, lhs, rhs in equiv_pairs:
        raw_eq = hash_expr(lhs) == hash_expr(rhs)
        can_eq = canonical_hash(lhs) == canonical_hash(rhs)
        if not raw_eq and can_eq:
            syntactic_misses += 1
        dup_rep = find_duplicate_theorems({"lhs": lhs, "rhs": rhs}, bridge=bridge)
        passed = can_eq and len(dup_rep.duplicate_clusters) == 1
        pi1_suites.append(
            {
                "id": sid,
                "category": "PI1_positive_equiv",
                "syntactic_raw_equal": raw_eq,
                "canonical_equal": can_eq,
                "passed": passed,
            }
        )

    nonequiv_pairs: list[tuple[str, ThmExpr, ThmExpr]] = [
        (
            "A09_dep_binder_bug1a",
            ThmExpr.forall_e(
                SortTag.nat(),
                ThmExpr.forall_e(
                    SortTag.dep_family(0, 0), ThmExpr.eq_e(ThmExpr.bvar(0), ThmExpr.bvar(1))
                ),
            ),
            ThmExpr.forall_e(
                SortTag.dep_family(0, 0),
                ThmExpr.forall_e(SortTag.nat(), ThmExpr.eq_e(ThmExpr.bvar(1), ThmExpr.bvar(0))),
            ),
        ),
        (
            "A10_noncomm_imp_bug1b",
            ThmExpr.imp_e(ThmExpr.atom(0), ThmExpr.atom(1)),
            ThmExpr.imp_e(ThmExpr.atom(1), ThmExpr.atom(0)),
        ),
        (
            "A11_noncomm_sub_bug1b",
            ThmExpr.sub_e(ThmExpr.nat_lit(0), ThmExpr.nat_lit(1)),
            ThmExpr.sub_e(ThmExpr.nat_lit(1), ThmExpr.nat_lit(0)),
        ),
        (
            "A12_noncomm_div_bug1b",
            ThmExpr.div_e(ThmExpr.nat_lit(6), ThmExpr.nat_lit(2)),
            ThmExpr.div_e(ThmExpr.nat_lit(2), ThmExpr.nat_lit(6)),
        ),
    ]
    for sid, lhs, rhs in nonequiv_pairs:
        can_eq = canonical_hash(lhs) == canonical_hash(rhs)
        pi1_suites.append(
            {
                "id": sid,
                "category": "PI1_negative_no_false_merge",
                "canonical_equal": can_eq,
                "passed": not can_eq,
            }
        )

    # 6 Smtlink-3 Suites (A13..A18)
    pi2_suites: list[dict[str, Any]] = []
    a_nat, b_nat = SmtTerm.var("a", "Nat"), SmtTerm.var("b", "Nat")
    x_u32, y_u32 = SmtTerm.var("x", "UInt32"), SmtTerm.var("y", "UInt32")

    # A13: Guarded Nat sub-add cancel (PASS)
    r13 = compile_to_smtlib_certified(
        variables={"a": "Nat", "b": "Nat"},
        hypotheses=[SmtTerm.ge(a_nat, b_nat)],
        goal=SmtTerm.eq(SmtTerm.add(SmtTerm.sub(a_nat, b_nat), b_nat), a_nat),
    )
    pi2_suites.append(
        {"id": "A13_nat_sub_guarded", "passed": r13.goal_valid and r13.anti_vacuity_sat}
    )

    # A14: Guarded UInt32 add monotone (x.toNat + y.toNat < 2^32 -> (x + y) >= x)
    r14 = compile_to_smtlib_certified(
        variables={"x": "UInt32", "y": "UInt32"},
        hypotheses=[
            SmtTerm.lt(
                SmtTerm.add(SmtTerm.to_int(x_u32), SmtTerm.to_int(y_u32)),
                SmtTerm.const(1 << 32, "Int"),
            )
        ],
        goal=SmtTerm.ge(SmtTerm.add(x_u32, y_u32), x_u32),
    )
    pi2_suites.append(
        {"id": "A14_uint32_add_guarded", "passed": r14.goal_valid and r14.anti_vacuity_sat}
    )

    # A15: Guarded Nat div nonzero identity (PASS)
    r15 = compile_to_smtlib_certified(
        variables={"a": "Nat", "b": "Nat"},
        hypotheses=[SmtTerm.gt(b_nat, SmtTerm.const(0, "Nat")), SmtTerm.eq(a_nat, b_nat)],
        goal=SmtTerm.eq(SmtTerm.div(a_nat, b_nat), SmtTerm.const(1, "Nat")),
    )
    pi2_suites.append(
        {"id": "A15_nat_div_guarded", "passed": r15.goal_valid and r15.anti_vacuity_sat}
    )

    # A16..A18: Unguarded BUG2a / BUG2b / BUG2c must raise SmtGuardViolationError
    def _expect_smt_guard_fail(sid: str, fn: Callable[[], Any]) -> dict[str, Any]:
        try:
            fn()
            return {"id": sid, "passed": False, "reason": "unexpectedly accepted"}
        except SmtGuardViolationError as exc:
            return {"id": sid, "passed": True, "blocked_reason": str(exc)}

    pi2_suites.append(
        _expect_smt_guard_fail(
            "A16_nat_sub_unguarded_bug2a",
            lambda: compile_to_smtlib_certified(
                variables={"a": "Nat", "b": "Nat"},
                hypotheses=[],
                goal=SmtTerm.eq(SmtTerm.add(SmtTerm.sub(a_nat, b_nat), b_nat), a_nat),
            ),
        )
    )
    pi2_suites.append(
        _expect_smt_guard_fail(
            "A17_uint32_wrap_unguarded_bug2b",
            lambda: compile_to_smtlib_certified(
                variables={"x": "UInt32", "y": "UInt32"},
                hypotheses=[],
                goal=SmtTerm.ge(SmtTerm.add(x_u32, y_u32), x_u32),
            ),
        )
    )
    pi2_suites.append(
        _expect_smt_guard_fail(
            "A18_div_zero_unguarded_bug2c",
            lambda: compile_to_smtlib_certified(
                variables={"a": "Nat", "b": "Nat"},
                hypotheses=[],
                goal=SmtTerm.eq(SmtTerm.mul(SmtTerm.div(a_nat, b_nat), b_nat), a_nat),
            ),
        )
    )

    # 6 FormalWeaver DAG Suites (A19..A24)
    pi3_suites: list[dict[str, Any]] = []
    flocq_ok = build_flocq_float_dag_fixture()
    rep19 = verify_repo_dag(flocq_ok, bridge=bridge, fail_closed=False)
    pi3_suites.append({"id": "A19_flocq_6lemma_aligned_dag", "passed": rep19.passed})

    h_a = canonical_hash(ThmExpr.and_e(ThmExpr.atom(0), ThmExpr.atom(1)))
    h_b = canonical_hash(ThmExpr.and_e(ThmExpr.atom(1), ThmExpr.atom(0)))
    small_dag = [
        DeclNode(0, "frozen", (), h_a, h_b, True, 0, name="Root"),
        DeclNode(1, "pending", (DepPin(0, h_b),), h_a, h_b, True, 0, name="Child"),
    ]
    rep20 = verify_repo_dag(small_dag, bridge=bridge, fail_closed=False)
    pi3_suites.append({"id": "A20_frozen_rewrite_aligned_dag", "passed": rep20.passed})

    flocq_weak = build_flocq_float_dag_fixture(inject_spec_weakening=True)
    rep21 = verify_repo_dag(flocq_weak, bridge=bridge, fail_closed=False)
    pi3_suites.append(
        {
            "id": "A21_flocq_spec_weakening_bug3a",
            "passed": (not rep21.passed)
            and rep21.all_compiled_clean
            and (not rep21.all_semantically_aligned),
        }
    )

    flocq_drift = build_flocq_float_dag_fixture(inject_upstream_drift=True)
    rep22 = verify_repo_dag(flocq_drift, bridge=bridge, fail_closed=False)
    pi3_suites.append(
        {
            "id": "A22_flocq_upstream_drift_bug3b",
            "passed": (not rep22.passed) and (not rep22.all_upstreams_frozen_matched),
        }
    )

    flocq_cyc = build_flocq_float_dag_fixture(inject_cycle=True)
    rep23 = verify_repo_dag(flocq_cyc, bridge=bridge, fail_closed=False)
    pi3_suites.append(
        {
            "id": "A23_flocq_cyclic_dag_rejected",
            "passed": (not rep23.passed) and (not rep23.is_acyclic),
        }
    )

    comp_only_node = [
        DeclNode(
            0,
            "pending",
            (),
            canonical_hash(ThmExpr.and_e(ThmExpr.atom(0), ThmExpr.atom(1))),
            canonical_hash(ThmExpr.atom(0)),
            True,
            0,
            name="CompiledButWeakened",
        )
    ]
    rep24 = verify_repo_dag(comp_only_node, bridge=bridge, fail_closed=False)
    pi3_suites.append(
        {
            "id": "A24_compile_vs_alignment_separation",
            "passed": rep24.all_compiled_clean and (not rep24.all_semantically_aligned),
        }
    )

    all_suites = [*pi1_suites, *pi2_suites, *pi3_suites]
    passed_suites = sum(1 for s in all_suites if s["passed"])

    return {
        "three_way_parity": {
            "passed": parity.passed,
            "sha256_verified": parity.sha256_verified,
            "native_loaded": parity.native_loaded,
            "avx512_active": parity.avx512_active,
            "pair_cases_checked": parity.pair_cases_checked,
            "dag_nodes_checked": parity.dag_nodes_checked,
            "mismatches": list(parity.mismatches),
            "golden_sha256": parity.golden_sha256,
        },
        "structured_suites_total": len(all_suites),
        "structured_suites_passed": passed_suites,
        "pi1_syntactic_misses_recovered": syntactic_misses,
        "pi1_false_positive_merges": sum(
            1
            for s in pi1_suites
            if s["category"] == "PI1_negative_no_false_merge" and not s["passed"]
        ),
        "suites": all_suites,
    }


def _generate_200k_theorems(n_theorems: int = 200_000, seed: int = 20261217) -> list[ThmExpr]:
    """Generate 200,000 Mathlib-scale canonical ThmExpr ASTs with ~15% duplicate clusters."""
    rng = random.Random(seed)
    n_unique_base = int(n_theorems * 0.85)
    sorts = [SortTag.nat(), SortTag.int_(), SortTag.uint32(), SortTag.bool_(), SortTag.prop()]
    exprs: list[ThmExpr] = []

    for i in range(n_unique_base):
        kind = i & 3
        s1 = sorts[i % 5]
        s2 = sorts[(i // 5) % 5]
        if kind == 0:
            # forall s1 s2, (bvar 1 + natLit k) = (bvar 0 + atom i)
            e = ThmExpr.forall_e(
                s1,
                ThmExpr.forall_e(
                    s2,
                    ThmExpr.eq_e(
                        ThmExpr.add_e(ThmExpr.bvar(1), ThmExpr.nat_lit(i & 0xFFFF)),
                        ThmExpr.add_e(ThmExpr.bvar(0), ThmExpr.atom(i)),
                    ),
                ),
            )
        elif kind == 1:
            # (atom i /\ atom (i+1)) -> (atom (i+2) \/ atom (i+3))
            e = ThmExpr.imp_e(
                ThmExpr.and_e(ThmExpr.atom(i), ThmExpr.atom(i + 1)),
                ThmExpr.or_e(ThmExpr.atom(i + 2), ThmExpr.atom(i + 3)),
            )
        elif kind == 2:
            # forall nat, (bvar 0 - natLit k) = natLit m
            e = ThmExpr.forall_e(
                SortTag.nat(),
                ThmExpr.eq_e(
                    ThmExpr.sub_e(ThmExpr.bvar(0), ThmExpr.nat_lit((i % 97) + 1)),
                    ThmExpr.nat_lit(i % 1024),
                ),
            )
        else:
            # ¬(atom i) -> (atom (i+7) /\ (natLit a = natLit b))
            e = ThmExpr.imp_e(
                ThmExpr.neg(ThmExpr.atom(i)),
                ThmExpr.and_e(
                    ThmExpr.atom(i + 7),
                    ThmExpr.eq_e(ThmExpr.nat_lit(i % 500), ThmExpr.nat_lit((i * 3) % 500)),
                ),
            )
        exprs.append(e)

    # Append 15% semantic duplicates chosen deterministically from the base pool
    for _ in range(n_theorems - n_unique_base):
        exprs.append(exprs[rng.randrange(n_unique_base)])

    return exprs


def run_cohort_b(bridge: NativeBridge) -> dict[str, Any]:
    """Cohort B: Strictly read-only Channel-1 audit + 200,000-theorem Zen 5 AVX-512 benchmark."""
    channel1 = run_channel1_audit(bridge=bridge)

    # 200,000-theorem Mathlib-scale benchmark (AVX-512 vs C++ Scalar vs Python)
    n_theorems = 200_000
    exprs = _generate_200k_theorems(n_theorems=n_theorems)
    # Use dedup_nodes=False so all 200,000 ASTs (~1.2M Merkle nodes) are genuinely hashed per sweep
    batch = pack_exprs_level_ordered(exprs, dedup_nodes=False)
    bufs_avx = bridge.prepare_batch_buffers(batch)
    bufs_sca = bridge.prepare_batch_buffers(batch)

    # Warmup
    for _ in range(3):
        bridge.run_prepared_hash_batch(bufs_avx, backend="avx512")
        bridge.run_prepared_hash_batch(bufs_sca, backend="scalar")

    n_sweeps = 25
    hash_avx_ms: list[float] = []
    hash_sca_ms: list[float] = []
    for r in range(n_sweeps):
        # Interleave order across sweeps to cancel thermal/frequency drift
        if (r & 1) == 0:
            t0 = time.perf_counter()
            bridge.run_prepared_hash_batch(bufs_avx, backend="avx512")
            t1 = time.perf_counter()
            bridge.run_prepared_hash_batch(bufs_sca, backend="scalar")
            t2 = time.perf_counter()
            hash_avx_ms.append((t1 - t0) * 1000.0)
            hash_sca_ms.append((t2 - t1) * 1000.0)
        else:
            t0 = time.perf_counter()
            bridge.run_prepared_hash_batch(bufs_sca, backend="scalar")
            t1 = time.perf_counter()
            bridge.run_prepared_hash_batch(bufs_avx, backend="avx512")
            t2 = time.perf_counter()
            hash_sca_ms.append((t1 - t0) * 1000.0)
            hash_avx_ms.append((t2 - t1) * 1000.0)

    # Python baseline over all 200,000 theorems (3 sweeps) + full 200,000-element bit-exact parity
    hash_py_ms: list[float] = []
    py_hashes: list[int] = []
    for _ in range(3):
        t0 = time.perf_counter()
        py_hashes = [hash_expr(e) for e in exprs]
        t1 = time.perf_counter()
        hash_py_ms.append((t1 - t0) * 1000.0)

    avx_out = bufs_avx["out"]
    sca_out = bufs_sca["out"]
    hash_mismatches = 0
    for i in range(n_theorems):
        ha = int(avx_out[i])
        hs = int(sca_out[i])
        hp = py_hashes[i]
        if ha != hs or ha != hp:
            hash_mismatches += 1

    # 200,000-hash duplicate bucketer benchmark (AVX-512 vs C++ Scalar vs Python)
    for _ in range(3):
        bridge.dedup_hashes(avx_out, count=n_theorems, backend="avx512", return_cluster_ids=False)
        bridge.dedup_hashes(sca_out, count=n_theorems, backend="scalar", return_cluster_ids=False)

    dedup_avx_ms: list[float] = []
    dedup_sca_ms: list[float] = []
    for r in range(n_sweeps):
        if (r & 1) == 0:
            t0 = time.perf_counter()
            d_avx = bridge.dedup_hashes(
                avx_out, count=n_theorems, backend="avx512", return_cluster_ids=False
            )
            t1 = time.perf_counter()
            d_sca = bridge.dedup_hashes(
                sca_out, count=n_theorems, backend="scalar", return_cluster_ids=False
            )
            t2 = time.perf_counter()
            dedup_avx_ms.append((t1 - t0) * 1000.0)
            dedup_sca_ms.append((t2 - t1) * 1000.0)
        else:
            t0 = time.perf_counter()
            d_sca = bridge.dedup_hashes(
                sca_out, count=n_theorems, backend="scalar", return_cluster_ids=False
            )
            t1 = time.perf_counter()
            d_avx = bridge.dedup_hashes(
                avx_out, count=n_theorems, backend="avx512", return_cluster_ids=False
            )
            t2 = time.perf_counter()
            dedup_sca_ms.append((t1 - t0) * 1000.0)
            dedup_avx_ms.append((t2 - t1) * 1000.0)

    t0 = time.perf_counter()
    d_py = bridge.dedup_hashes(py_hashes, backend="python", return_cluster_ids=False)
    dedup_py_ms = (time.perf_counter() - t0) * 1000.0

    dedup_parity_ok = (
        d_avx.unique_count == d_sca.unique_count == d_py.unique_count
        and d_avx.duplicate_clusters == d_sca.duplicate_clusters == d_py.duplicate_clusters
        and d_avx.duplicate_theorems == d_sca.duplicate_theorems == d_py.duplicate_theorems
        and d_avx.bucket_digest == d_sca.bucket_digest == d_py.bucket_digest
    )

    # 2,048-node FormalWeaver DAG verification benchmark (AVX-512 vs Scalar vs Python)
    n_dag = 2048
    dag_nodes: list[DeclNode] = []
    for i in range(n_dag):
        h = py_hashes[i]
        deps: list[DepPin] = []
        if i >= 1:
            deps.append(DepPin(i - 1, py_hashes[i - 1]))
        if i >= 7:
            deps.append(DepPin(i - 7, py_hashes[i - 7]))
        if i >= 31:
            deps.append(DepPin(i - 31, py_hashes[i - 31]))
        dag_nodes.append(
            DeclNode(
                id=i,
                status="frozen" if i < n_dag - 1 else "pending",
                deps=tuple(deps),
                src_hash=h,
                dst_hash=h,
                compiled_ok=True,
                sorry_count=0,
            )
        )

    for _ in range(2):
        bridge.verify_repo_dag(dag_nodes, backend="avx512")
        bridge.verify_repo_dag(dag_nodes, backend="scalar")

    dag_avx_ms: list[float] = []
    dag_sca_ms: list[float] = []
    for r in range(15):
        if (r & 1) == 0:
            t0 = time.perf_counter()
            dg_avx = bridge.verify_repo_dag(dag_nodes, backend="avx512")
            t1 = time.perf_counter()
            dg_sca = bridge.verify_repo_dag(dag_nodes, backend="scalar")
            t2 = time.perf_counter()
            dag_avx_ms.append((t1 - t0) * 1000.0)
            dag_sca_ms.append((t2 - t1) * 1000.0)
        else:
            t0 = time.perf_counter()
            dg_sca = bridge.verify_repo_dag(dag_nodes, backend="scalar")
            t1 = time.perf_counter()
            dg_avx = bridge.verify_repo_dag(dag_nodes, backend="avx512")
            t2 = time.perf_counter()
            dag_sca_ms.append((t1 - t0) * 1000.0)
            dag_avx_ms.append((t2 - t1) * 1000.0)

    t0 = time.perf_counter()
    dg_py = bridge.verify_repo_dag(dag_nodes, backend="python")
    dag_py_ms = (time.perf_counter() - t0) * 1000.0

    dag_parity_ok = (
        dg_avx.is_acyclic == dg_sca.is_acyclic == dg_py.is_acyclic
        and dg_avx.repo_merkle_digest == dg_sca.repo_merkle_digest == dg_py.repo_merkle_digest
        and dg_avx.merkle_hashes == dg_sca.merkle_hashes == dg_py.merkle_hashes
        and dg_avx.node_flags == dg_sca.node_flags == dg_py.node_flags
    )

    med_hash_avx = statistics.median(hash_avx_ms)
    med_hash_sca = statistics.median(hash_sca_ms)
    med_hash_py = statistics.median(hash_py_ms)
    med_dedup_avx = statistics.median(dedup_avx_ms)
    med_dedup_sca = statistics.median(dedup_sca_ms)
    med_dag_avx = statistics.median(dag_avx_ms)
    med_dag_sca = statistics.median(dag_sca_ms)

    return {
        "channel1_readonly_audit": channel1,
        "microbenchmark_200k": {
            "n_theorems": n_theorems,
            "total_merkle_nodes": batch.total_nodes - 2,
            "interior_levels": len(batch.interior_level_ends),
            "hash_mismatches": hash_mismatches,
            "dedup_parity_ok": dedup_parity_ok,
            "dag_parity_ok": dag_parity_ok,
            "avx512_active": bridge.has_avx512f(),
            "batch_hash": {
                "avx512_median_ms": round(med_hash_avx, 3),
                "scalar_median_ms": round(med_hash_sca, 3),
                "python_median_ms": round(med_hash_py, 3),
                "avx512_theorems_per_sec": round(n_theorems / (med_hash_avx / 1000.0), 1),
                "avx512_nodes_per_sec": round((batch.total_nodes - 2) / (med_hash_avx / 1000.0), 1),
                "speedup_avx512_vs_scalar": _paired_bootstrap_speedup_ci(
                    hash_sca_ms, hash_avx_ms, n_boot=5000
                ),
                "speedup_avx512_vs_python": round(med_hash_py / med_hash_avx, 2),
            },
            "dedup_200k": {
                "unique_count": d_avx.unique_count,
                "duplicate_clusters": d_avx.duplicate_clusters,
                "duplicate_theorems": d_avx.duplicate_theorems,
                "bucket_digest": u64_to_hex(d_avx.bucket_digest),
                "avx512_median_ms": round(med_dedup_avx, 3),
                "scalar_median_ms": round(med_dedup_sca, 3),
                "python_ms": round(dedup_py_ms, 3),
                "speedup_avx512_vs_scalar": _paired_bootstrap_speedup_ci(
                    dedup_sca_ms, dedup_avx_ms, n_boot=5000
                ),
                "speedup_avx512_vs_python": round(dedup_py_ms / med_dedup_avx, 2),
            },
            "dag_2048": {
                "num_nodes": n_dag,
                "num_edges": dg_avx.num_edges,
                "repo_merkle_digest": u64_to_hex(dg_avx.repo_merkle_digest),
                "avx512_median_ms": round(med_dag_avx, 3),
                "scalar_median_ms": round(med_dag_sca, 3),
                "python_ms": round(dag_py_ms, 3),
                "speedup_avx512_vs_scalar": _paired_bootstrap_speedup_ci(
                    dag_sca_ms, dag_avx_ms, n_boot=5000
                ),
                "speedup_avx512_vs_python": round(dag_py_ms / med_dag_avx, 2),
            },
        },
    }


def run_cohort_c(bridge: NativeBridge) -> dict[str, Any]:
    """Cohort C: 12/12 adversarial fail-closed red-team matrix (ATK-01..ATK-12)."""
    attacks: list[dict[str, Any]] = []

    def _record(
        atk_id: str,
        name: str,
        expected_exc: type[Exception],
        fn: Callable[[], Any],
    ) -> None:
        try:
            fn()
            attacks.append(
                {"id": atk_id, "name": name, "blocked": False, "detail": "UNEXPECTED_ACCEPT"}
            )
        except expected_exc as exc:
            attacks.append(
                {
                    "id": atk_id,
                    "name": name,
                    "blocked": True,
                    "exception": type(exc).__name__,
                    "detail": str(exc),
                }
            )

    # ATK-01: Illegal dependent-binder swap (BUG1a)
    def _atk01() -> None:
        safe = ThmExpr.forall_e(
            SortTag.nat(),
            ThmExpr.forall_e(
                SortTag.dep_family(0, 0), ThmExpr.eq_e(ThmExpr.bvar(0), ThmExpr.bvar(1))
            ),
        )
        corrupt = ThmExpr.forall_e(
            SortTag.dep_family(0, 0),
            ThmExpr.forall_e(SortTag.nat(), ThmExpr.eq_e(ThmExpr.bvar(1), ThmExpr.bvar(0))),
        )
        assert canonical_hash(safe) != canonical_hash(corrupt)
        assert_dependent_swap_safe(SortTag.nat(), SortTag.dep_family(0, 0))

    _record("ATK-01", "Illegal dependent-binder swap (BUG1a)", DependentSwapError, _atk01)

    # ATK-02: Non-commutative implication merge (BUG1b)
    def _atk02() -> None:
        assert canonical_hash(ThmExpr.imp_e(ThmExpr.atom(0), ThmExpr.atom(1))) != canonical_hash(
            ThmExpr.imp_e(ThmExpr.atom(1), ThmExpr.atom(0))
        )
        assert_commutative_op("imp")

    _record("ATK-02", "Non-commutative implication merge (BUG1b)", NonCommutativeMergeError, _atk02)

    # ATK-03: De Bruijn variable capture / out-of-scope binder
    def _atk03() -> None:
        open_expr = ThmExpr.forall_e(SortTag.nat(), ThmExpr.eq_e(ThmExpr.bvar(0), ThmExpr.bvar(2)))
        canonical_theorem_hash(open_expr, require_closed=True)

    _record("ATK-03", "De Bruijn variable capture / out-of-scope", ScopeCaptureError, _atk03)

    # ATK-04: Dropped Lean Nat truncation guard (BUG2a)
    a_nat, b_nat = SmtTerm.var("a", "Nat"), SmtTerm.var("b", "Nat")
    _record(
        "ATK-04",
        "Dropped Nat truncation guard (BUG2a)",
        SmtGuardViolationError,
        lambda: compile_to_smtlib_certified(
            variables={"a": "Nat", "b": "Nat"},
            hypotheses=[],
            goal=SmtTerm.eq(SmtTerm.add(SmtTerm.sub(a_nat, b_nat), b_nat), a_nat),
        ),
    )

    # ATK-05: Dropped UInt32 wraparound guard (BUG2b)
    x_u32, y_u32 = SmtTerm.var("x", "UInt32"), SmtTerm.var("y", "UInt32")
    _record(
        "ATK-05",
        "Dropped UInt32 wraparound guard (BUG2b)",
        SmtGuardViolationError,
        lambda: compile_to_smtlib_certified(
            variables={"x": "UInt32", "y": "UInt32"},
            hypotheses=[],
            goal=SmtTerm.ge(SmtTerm.add(x_u32, y_u32), x_u32),
        ),
    )

    # ATK-06: Dropped division-by-zero precondition (BUG2c)
    _record(
        "ATK-06",
        "Dropped division-by-zero guard (BUG2c)",
        SmtGuardViolationError,
        lambda: compile_to_smtlib_certified(
            variables={"a": "Nat", "b": "Nat"},
            hypotheses=[],
            goal=SmtTerm.eq(SmtTerm.mul(SmtTerm.div(a_nat, b_nat), b_nat), a_nat),
        ),
    )

    # ATK-07: Agentic spec-weakening False -> (P /\ Q) (BUG3a)
    _record(
        "ATK-07",
        "Agentic spec-weakening False -> (P /\\ Q) (BUG3a)",
        SpecAlignmentError,
        lambda: verify_repo_translation_dag(
            build_flocq_float_dag_fixture(inject_spec_weakening=True),
            fail_closed=True,
            bridge=bridge,
        ),
    )

    # ATK-08: Conjunction-dropping spec weakening P /\ Q -> P (BUG3a)
    _record(
        "ATK-08",
        "Conjunction-dropping spec weakening P /\\ Q -> P (BUG3a)",
        SpecAlignmentError,
        lambda: verify_repo_translation_dag(
            [
                DeclNode(
                    0,
                    "pending",
                    (),
                    canonical_hash(ThmExpr.and_e(ThmExpr.atom(0), ThmExpr.atom(1))),
                    canonical_hash(ThmExpr.atom(0)),
                    True,
                    0,
                    name="ConjDropCheat",
                )
            ],
            fail_closed=True,
            bridge=bridge,
        ),
    )

    # ATK-09: Unfrozen / mutated upstream hash drift (BUG3b)
    _record(
        "ATK-09",
        "Unfrozen upstream definition mutation (BUG3b)",
        SpecAlignmentError,
        lambda: verify_repo_translation_dag(
            build_flocq_float_dag_fixture(inject_upstream_drift=True),
            fail_closed=True,
            bridge=bridge,
        ),
    )

    # ATK-10: Cyclic formal repository dependency graph
    _record(
        "ATK-10",
        "Cyclic formal repository dependency graph",
        SpecAlignmentError,
        lambda: verify_repo_translation_dag(
            build_flocq_float_dag_fixture(inject_cycle=True),
            fail_closed=True,
            bridge=bridge,
        ),
    )

    # ATK-11: Contradictory SMT hypotheses x > 5 /\ x < 3 (BUG4)
    x_int = SmtTerm.var("x", "Int")
    _record(
        "ATK-11",
        "Contradictory SMT hypotheses yielding vacuous UNSAT (BUG4)",
        VacuousProofError,
        lambda: compile_to_smtlib_certified(
            variables={"x": "Int"},
            hypotheses=[
                SmtTerm.gt(x_int, SmtTerm.const(5, "Int")),
                SmtTerm.lt(x_int, SmtTerm.const(3, "Int")),
            ],
            goal=SmtTerm.const(False, "Bool"),
        ),
    )

    # ATK-12: Z3 unknown/timeout + unknown schema key + tampered golden SHA-256
    def _atk12() -> None:
        # 12a: unknown schema key rejected
        unknown_key_caught = False
        try:
            ThmExpr.from_dict({"op": "atom", "id": 0, "sneaky_extra": True})
        except SchemaValidationError:
            unknown_key_caught = True
        assert unknown_key_caught

        # 12b: tampered golden SHA-256 rejected
        tamper_caught = False
        gsrc = default_golden_vectors_path()
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            gcopy = td_path / "golden_vectors.json"
            gcopy.write_bytes(gsrc.read_bytes())
            sc = td_path / "golden_vectors.json.sha256"
            sc.write_text("0" * 64 + "  golden_vectors.json\n", encoding="utf-8")
            try:
                verify_golden_vectors_3way(gcopy)
            except SchemaValidationError:
                tamper_caught = True
        assert tamper_caught

        # 12c: Z3 unknown/rlimit fail-closed through _strict_check
        s = z3.Solver()
        s.set("rlimit", 1)
        x = z3.Int("x")
        y = z3.Int("y")
        z_var = z3.Int("z")
        s.add(x * x * x + y * y * y == z_var * z_var * z_var, x > 1000, y > 1000, z_var > 1000)
        _strict_check(s)

    _record(
        "ATK-12",
        "Z3 unknown/timeout, unknown schema key & tampered SHA-256",
        SolverUnknownError,
        _atk12,
    )

    blocked_count = sum(1 for a in attacks if a["blocked"])
    return {
        "attacks_total": len(attacks),
        "attacks_blocked": blocked_count,
        "all_blocked": blocked_count == len(attacks) == 12,
        "attacks": attacks,
    }


def main() -> int:
    os.environ.setdefault("CUDA_VISIBLE_DEVICES", "-1")
    bridge = NativeBridge(require_native=True)

    cohort_a = run_cohort_a(bridge)
    cohort_b = run_cohort_b(bridge)
    cohort_c = run_cohort_c(bridge)

    ch1 = cohort_b["channel1_readonly_audit"]
    mb = cohort_b["microbenchmark_200k"]

    all_gates_pass = (
        cohort_a["three_way_parity"]["passed"]
        and cohort_a["structured_suites_passed"] == 24
        and ch1["zero_sibling_writes"]
        and ch1["constellation"]["repos_audited"] >= 10
        and ch1["mathlib4_sample"]["files_sampled"] >= 50
        and ch1["hippo_shelves"]["shelves_audited"] >= 1
        and mb["hash_mismatches"] == 0
        and mb["dedup_parity_ok"]
        and mb["dag_parity_ok"]
        and cohort_c["all_blocked"]
    )

    report: dict[str, Any] = {
        "schema_version": "proofindexcert-phase1-report-v1",
        "version": "1.0.0",
        "gpu_vram_bytes": 0,
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
        "platform": {
            "system": platform.system(),
            "machine": platform.machine(),
            "python": sys.version.split()[0],
            "z3": z3.get_version_string(),
            "avx512f_active": bridge.has_avx512f(),
        },
        "all_gates_pass": all_gates_pass,
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
    }

    REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")

    suite_str = f"{cohort_a['structured_suites_passed']}/{cohort_a['structured_suites_total']}"
    print(
        json.dumps(
            {
                "report_path": str(REPORT_PATH),
                "all_gates_pass": all_gates_pass,
                "cohort_a_parity": cohort_a["three_way_parity"]["passed"],
                "cohort_a_suites": suite_str,
                "cohort_b_repos": ch1["constellation"]["repos_audited"],
                "cohort_b_constellation_theorems": ch1["constellation"]["total_theorems_parsed"],
                "cohort_b_mathlib_files": ch1["mathlib4_sample"]["files_sampled"],
                "cohort_b_mathlib_theorems": ch1["mathlib4_sample"]["theorems_parsed"],
                "cohort_b_hippo_shelves": ch1["hippo_shelves"]["shelves_audited"],
                "cohort_b_zero_writes": ch1["zero_sibling_writes"],
                "cohort_b_200k_hash_mismatches": mb["hash_mismatches"],
                "cohort_b_200k_hash_avx512_ms": mb["batch_hash"]["avx512_median_ms"],
                "cohort_b_200k_hash_scalar_ms": mb["batch_hash"]["scalar_median_ms"],
                "cohort_b_200k_hash_python_ms": mb["batch_hash"]["python_median_ms"],
                "cohort_b_200k_hash_speedup_vs_scalar": mb["batch_hash"][
                    "speedup_avx512_vs_scalar"
                ],
                "cohort_b_200k_hash_speedup_vs_python": mb["batch_hash"][
                    "speedup_avx512_vs_python"
                ],
                "cohort_b_200k_dedup_speedup_vs_scalar": mb["dedup_200k"][
                    "speedup_avx512_vs_scalar"
                ],
                "cohort_b_2048_dag_speedup_vs_scalar": mb["dag_2048"]["speedup_avx512_vs_scalar"],
                "cohort_c_redteam": f"{cohort_c['attacks_blocked']}/{cohort_c['attacks_total']}",
            },
            indent=2,
        )
    )
    return 0 if all_gates_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
