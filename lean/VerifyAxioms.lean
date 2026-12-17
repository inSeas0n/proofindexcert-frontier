import ProofIndexCert

/-!
# VerifyAxioms.lean — Complete Axiom Audit for All 6 Pure-Init Lean 4.37.0 Modules

Verifies every theorem across `ThmExprIR`, `RewriteHash`, `SmtRewriteLower`,
`RepoDAGAlignment`, `AntiVacuityGuard`, and `GoldenAndChallenge` (`>= 42` theorems).
-/

-- Module 1: ProofIndexCert.IR (10 theorems)
#print axioms ProofIndexCert.IR.hashExpr_deterministic
#print axioms ProofIndexCert.IR.hashSortTag_deterministic
#print axioms ProofIndexCert.IR.toDeBruijn_alpha_invariance_refl
#print axioms ProofIndexCert.IR.toDeBruijn_alpha_invariance_hash
#print axioms ProofIndexCert.IR.depFamily_freeVar_iff
#print axioms ProofIndexCert.IR.nonDep_sort_no_freeVar
#print axioms ProofIndexCert.IR.evalProp_top_inhabited
#print axioms ProofIndexCert.IR.evalProp_refl_inhabited
#print axioms ProofIndexCert.IR.evalVal_env_agree
#print axioms ProofIndexCert.IR.evalProp_env_agree
#print axioms ProofIndexCert.IR.wellScoped_closed_eval_indep

-- Module 2: ProofIndexCert.RewriteHash (14+ theorems)
#print axioms ProofIndexCert.RewriteHash.swapBVar01_involutive
#print axioms ProofIndexCert.RewriteHash.evalVal_swapBVar01
#print axioms ProofIndexCert.RewriteHash.evalProp_swapBVar01
#print axioms ProofIndexCert.RewriteHash.curry_equiv_prop
#print axioms ProofIndexCert.RewriteHash.evalProp_curry_iff
#print axioms ProofIndexCert.RewriteHash.evalProp_comm_ops_iff
#print axioms ProofIndexCert.RewriteHash.swapBinders_indep_equiv
#print axioms ProofIndexCert.RewriteHash.evalProp_swapAdjOnce
#print axioms ProofIndexCert.RewriteHash.evalProp_sortBindersIter
#print axioms ProofIndexCert.RewriteHash.canonicalize_sound_prop
#print axioms ProofIndexCert.RewriteHash.canon_hash_invariance_curry_example
#print axioms ProofIndexCert.RewriteHash.canon_hash_invariance_comm_examples
#print axioms ProofIndexCert.RewriteHash.canon_hash_invariance_indep_binders
#print axioms ProofIndexCert.RewriteHash.bug1a_dependent_binder_swap_refuted
#print axioms ProofIndexCert.RewriteHash.bug1b_noncomm_imp_refuted
#print axioms ProofIndexCert.RewriteHash.bug1b_noncomm_sub_refuted
#print axioms ProofIndexCert.RewriteHash.bug1b_noncomm_div_refuted

-- Module 3: ProofIndexCert.SmtRewriteLower (10 theorems)
#print axioms ProofIndexCert.SmtRewriteLower.nat_sub_lower_exact
#print axioms ProofIndexCert.SmtRewriteLower.nat_sub_add_cancel_guarded
#print axioms ProofIndexCert.SmtRewriteLower.uint32_add_lower_exact
#print axioms ProofIndexCert.SmtRewriteLower.uint32_add_monotone_guarded
#print axioms ProofIndexCert.SmtRewriteLower.nat_div_mul_guarded
#print axioms ProofIndexCert.SmtRewriteLower.smtlink_refutation_soundness
#print axioms ProofIndexCert.SmtRewriteLower.smtlink_chain_trans
#print axioms ProofIndexCert.SmtRewriteLower.bug2a_dropped_nat_truncation_counterexample
#print axioms ProofIndexCert.SmtRewriteLower.bug2b_dropped_uint32_wraparound_counterexample
#print axioms ProofIndexCert.SmtRewriteLower.bug2c_dropped_div_zero_counterexample

-- Module 4: ProofIndexCert.RepoDAGAlignment (10 theorems)
#print axioms ProofIndexCert.RepoDAGAlignment.strictTopoOrder_no_self_loop
#print axioms ProofIndexCert.RepoDAGAlignment.strictTopoOrder_no_two_cycle
#print axioms ProofIndexCert.RepoDAGAlignment.strictTopoOrder_path_monotone
#print axioms ProofIndexCert.RepoDAGAlignment.strictTopoOrder_acyclic
#print axioms ProofIndexCert.RepoDAGAlignment.frozen_upstream_preservation
#print axioms ProofIndexCert.RepoDAGAlignment.checkNodeAlignedBool_iff
#print axioms ProofIndexCert.RepoDAGAlignment.compile_only_insufficient_for_alignment
#print axioms ProofIndexCert.RepoDAGAlignment.bug3a_spec_weakening_false_imp_refuted
#print axioms ProofIndexCert.RepoDAGAlignment.bug3a_conjunction_drop_refuted
#print axioms ProofIndexCert.RepoDAGAlignment.bug3b_upstream_hash_drift_refuted

-- Module 5: ProofIndexCert.AntiVacuityGuard (7 theorems)
#print axioms ProofIndexCert.AntiVacuityGuard.certified_verdict_implies_all
#print axioms ProofIndexCert.AntiVacuityGuard.certified_verdict_witness_valid
#print axioms ProofIndexCert.AntiVacuityGuard.certified_verdict_excludes_false
#print axioms ProofIndexCert.AntiVacuityGuard.bug4_unguarded_unsat_admits_false
#print axioms ProofIndexCert.AntiVacuityGuard.bug4_contradictory_hyp_unsat
#print axioms ProofIndexCert.AntiVacuityGuard.valid_nat_sub_hyp_inhabited
#print axioms ProofIndexCert.AntiVacuityGuard.three_way_parity_transitive

-- Module 6: ProofIndexCert.Golden (8 theorems)
#print axioms ProofIndexCert.Golden.golden_all_pair_cases_verified
#print axioms ProofIndexCert.Golden.golden_nested_3binder_perm_hash_eq
#print axioms ProofIndexCert.Golden.golden_same_sort_binder_swap_hash_eq
#print axioms ProofIndexCert.Golden.golden_dep_binder_not_swapped
#print axioms ProofIndexCert.Golden.golden_dag_aligned_all_pass
#print axioms ProofIndexCert.Golden.golden_dag_weakened_leaf_rejected
#print axioms ProofIndexCert.Golden.golden_dag_strict_topo_order
#print axioms ProofIndexCert.Golden.golden_smt_witnesses_exact
