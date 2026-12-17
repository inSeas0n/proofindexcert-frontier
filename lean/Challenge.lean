import ProofIndexCert

/-!
# The Theorems of ProofIndexCert, Restated, and Their Axioms (`Challenge.lean`)

Structured after the Palomar minimal-import `Challenge.lean` convention (Pure `Init`-only
Lean 4.37.0, `0` Mathlib):
- Definitional unfolding `example`s show by `rfl` how every predicate and operator unfolds
  into primitive Lean `Init` types (`Nat`, `Int`, `UInt64`, `Bool`, `List`).
- Theorem `example`s restate all 26 curated headline theorems across `PI1`–`PI4` and
  `BUG1a`–`BUG4` with full un-abbreviated types.
- Every `#guard_msgs` block pins the exact live axiom footprint strictly within
  `{propext, Classical.choice, Quot.sound}` (16 zero-axiom, 6 `[propext]`-only,
  1 `[propext, Quot.sound]`, 3 `[propext, Classical.choice, Quot.sound]`; 0 `sorryAx`,
  0 `native_decide`, 0 `Lean.ofReduceBool`, 0 `bv_decide`, 0 `grind`).
-/

open ProofIndexCert.IR
open ProofIndexCert.RewriteHash
open ProofIndexCert.SmtRewriteLower
open ProofIndexCert.RepoDAGAlignment
open ProofIndexCert.AntiVacuityGuard
open ProofIndexCert.Golden

namespace ProofIndexCert.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example : unaryPad = 0x6a09e667f3bcc908 := rfl
example : u32Mod = 4294967296 := rfl
example (a b : Nat) : subNat a b = a - b := rfl
example (x y : Nat) : addU32 x y = (x + y) % u32Mod := rfl
example (a b : Nat) : natSubGuard a b = (b ≤ a) := rfl
example (x y : Nat) : u32AddGuard x y = (x < u32Mod ∧ y < u32Mod ∧ x + y < u32Mod) := rfl
example (tyA tyB : SortTag) : canSwapBinders tyA tyB = !(tyHasFreeVar tyB 0) := rfl
example (e : ThmExpr) : canonicalize e = canonBody (sortAllBinders e) := rfl
example (e : ThmExpr) : canonicalHash e = hashExpr (canonicalize e) := rfl
example (v : DeclNode) : compiledClean v = (v.compiledOk = true ∧ v.sorryCount = 0) := rfl
example (v : DeclNode) : semanticallyAligned v = (compiledClean v ∧ v.dstHash = v.srcHash) := rfl
example (x : Nat) : bug4ContradictoryHyp x = (5 < x ∧ x < 3) := rfl
example {α : Type} (H : α → Prop) (φ : α → Bool) :
    CertifiedVerdict H φ = (Satisfiable H ∧ NegRefuted H φ) := rfl

/-! ## Headline Theorems Restated (`PI1`–`PI4` & `BUG1a`–`BUG4`) -/

example (x y : String) :
    toDeBruijn [] (.forallE x .nat (.eqE (.var x) (.var x))) =
    toDeBruijn [] (.forallE y .nat (.eqE (.var y) (.var y))) :=
  toDeBruijn_alpha_invariance_refl x y

example (fid arg k : Nat) :
    tyHasFreeVar (.depFamily fid arg) k = true ↔ arg = k :=
  depFamily_freeVar_iff fid arg k

example (k : Nat) :
    tyHasFreeVar .prop k = false ∧ tyHasFreeVar .nat k = false ∧
    tyHasFreeVar .int k = false ∧ tyHasFreeVar .uint32 k = false ∧
    tyHasFreeVar .bool k = false :=
  nonDep_sort_no_freeVar k

example {e : ThmExpr} {α : Nat → Prop} {ρ1 ρ2 : Nat → Nat}
    (hclosed : wellScoped 0 e = true) :
    evalProp α ρ1 e ↔ evalProp α ρ2 e :=
  wellScoped_closed_eval_indep hclosed

example (P Q R : Prop) : ((P ∧ Q) → R) ↔ (P → Q → R) :=
  curry_equiv_prop P Q R

example (α : Nat → Prop) (ρ : Nat → Nat) (p q r : ThmExpr) :
    evalProp α ρ (.impE (.andE p q) r) ↔ evalProp α ρ (.impE p (.impE q r)) :=
  evalProp_curry_iff α ρ p q r

example (α : Nat → Prop) (ρ : Nat → Nat) (a b : ThmExpr) :
    (evalProp α ρ (.andE a b) ↔ evalProp α ρ (.andE b a)) ∧
    (evalProp α ρ (.orE a b) ↔ evalProp α ρ (.orE b a)) ∧
    (evalProp α ρ (.eqE a b) ↔ evalProp α ρ (.eqE b a)) ∧
    (evalProp α ρ (.addE a b) ↔ evalProp α ρ (.addE b a)) :=
  evalProp_comm_ops_iff α ρ a b

example (α : Nat → Prop) (ρ : Nat → Nat) (e : ThmExpr) :
    evalProp α ρ (canonicalize e) ↔ evalProp α ρ e :=
  canonicalize_sound_prop α ρ e

example :
    canonicalHash (.impE (.andE (.atom 0) (.atom 1)) (.atom 2)) =
    canonicalHash (.impE (.atom 0) (.impE (.atom 1) (.atom 2))) ∧
    canonicalHash (.impE (.andE (.atom 1) (.atom 0)) (.atom 2)) =
    canonicalHash (.impE (.atom 1) (.impE (.atom 0) (.atom 2))) ∧
    canonicalHash (.impE (.andE (.atom 0) (.atom 1)) (.atom 2)) =
    canonicalHash (.impE (.atom 1) (.impE (.atom 0) (.atom 2))) :=
  canon_hash_invariance_curry_example

example :
    canonicalHash (.forallE .nat (.forallE .bool (.eqE (.bvar 1) (.bvar 0)))) =
    canonicalHash (.forallE .bool (.forallE .nat (.eqE (.bvar 0) (.bvar 1)))) :=
  canon_hash_invariance_indep_binders

example :
    canSwapBinders .nat (.depFamily 0 0) = false ∧
    (∃ pos_x pos_y : Nat, pos_y < pos_x ∧ ¬ (pos_x < pos_y)) :=
  bug1a_dependent_binder_swap_refuted

example :
    (∃ P Q : Prop, ¬ ((P → Q) ↔ (Q → P))) ∧
    canonicalize (.impE (.atom 0) (.atom 1)) ≠ canonicalize (.impE (.atom 1) (.atom 0)) :=
  bug1b_noncomm_imp_refuted

example :
    (∃ a b : Nat, a - b ≠ b - a) ∧
    canonicalize (.subE (.natLit 0) (.natLit 1)) ≠ canonicalize (.subE (.natLit 1) (.natLit 0)) :=
  bug1b_noncomm_sub_refuted

example {a b : Nat} (h : natSubGuard a b) :
    Int.ofNat (subNat a b) = Int.ofNat a - Int.ofNat b :=
  nat_sub_lower_exact h

example {a b : Nat} (h : natSubGuard a b) :
    subNat a b + b = a :=
  nat_sub_add_cancel_guarded h

example {x y : Nat} (h : u32AddGuard x y) :
    addU32 x y = x + y :=
  uint32_add_lower_exact h

example {α : Type} (L : CertifiedLowering α) (href : smtNegRefuted L.guard L.smt) :
    ∀ x, L.guard x → L.src x = true :=
  smtlink_refutation_soundness L href

example : ∃ na nb : Nat, subNat na nb + nb ≠ na :=
  bug2a_dropped_nat_truncation_counterexample

example :
    ∃ bx by_ : Nat,
      bx < u32Mod ∧ by_ < u32Mod ∧
      addU32 bx by_ ≠ bx + by_ ∧ addU32 bx by_ < bx :=
  bug2b_dropped_uint32_wraparound_counterexample

example {rank : Nat → Nat} {edges : List (Nat × Nat)} {u : Nat}
    (hord : strictTopoOrder rank edges) (hcycle : DirPath edges u u) : False :=
  strictTopoOrder_acyclic hord hcycle

example {l1 l2 : Nat → Option DeclNode} {v : DeclNode}
    (hadm : upstreamsFrozenAndMatched l1 v)
    (hagree : ∀ pin, pin ∈ v.deps → l2 pin.upstreamId = l1 pin.upstreamId) :
    upstreamsFrozenAndMatched l2 v :=
  frozen_upstream_preservation hadm hagree

example :
    (∃ P Q : Prop, ¬ ((False → (P ∧ Q)) ↔ (P ∧ Q))) ∧
    canonicalize (.impE .bot (.andE (.atom 0) (.atom 1))) ≠
    canonicalize (.andE (.atom 0) (.atom 1)) :=
  bug3a_spec_weakening_false_imp_refuted

example :
    let uMutated : DeclNode :=
      { id := 1, status := .frozen, deps := [], srcHash := 101, dstHash := 202,
        compiledOk := true, sorryCount := 0 }
    let vChild : DeclNode :=
      { id := 2, status := .pending, deps := [{ upstreamId := 1, pinnedHash := 101 }],
        srcHash := 303, dstHash := 303, compiledOk := true, sorryCount := 0 }
    let lookup : Nat → Option DeclNode := fun i => if i = 1 then some uMutated else none
    ¬ upstreamsFrozenAndMatched lookup vChild :=
  bug3b_upstream_hash_drift_refuted

example {α : Type} {H : α → Prop} (hcert : CertifiedVerdict H (fun _ => false)) : False :=
  certified_verdict_excludes_false hcert

example : ¬ Satisfiable bug4ContradictoryHyp :=
  bug4_contradictory_hyp_unsat

example :
    goldenPairCases.all (fun c => (decide (canonicalize c.lhs = canonicalize c.rhs)) == c.expectEqual) = true :=
  golden_all_pair_cases_verified

/-! ## Exact Axiom Pinning (`#guard_msgs`) -/

/-- info: 'ProofIndexCert.IR.toDeBruijn_alpha_invariance_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.IR.toDeBruijn_alpha_invariance_refl

/-- info: 'ProofIndexCert.IR.depFamily_freeVar_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.IR.depFamily_freeVar_iff

/-- info: 'ProofIndexCert.IR.nonDep_sort_no_freeVar' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.IR.nonDep_sort_no_freeVar

/-- info: 'ProofIndexCert.IR.wellScoped_closed_eval_indep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.IR.wellScoped_closed_eval_indep

/-- info: 'ProofIndexCert.RewriteHash.curry_equiv_prop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RewriteHash.curry_equiv_prop

/-- info: 'ProofIndexCert.RewriteHash.evalProp_curry_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RewriteHash.evalProp_curry_iff

/-- info: 'ProofIndexCert.RewriteHash.evalProp_comm_ops_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RewriteHash.evalProp_comm_ops_iff

/-- info: 'ProofIndexCert.RewriteHash.canonicalize_sound_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RewriteHash.canonicalize_sound_prop

/-- info: 'ProofIndexCert.RewriteHash.canon_hash_invariance_curry_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RewriteHash.canon_hash_invariance_curry_example

/-- info: 'ProofIndexCert.RewriteHash.canon_hash_invariance_indep_binders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RewriteHash.canon_hash_invariance_indep_binders

/-- info: 'ProofIndexCert.RewriteHash.bug1a_dependent_binder_swap_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RewriteHash.bug1a_dependent_binder_swap_refuted

/-- info: 'ProofIndexCert.RewriteHash.bug1b_noncomm_imp_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RewriteHash.bug1b_noncomm_imp_refuted

/-- info: 'ProofIndexCert.RewriteHash.bug1b_noncomm_sub_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RewriteHash.bug1b_noncomm_sub_refuted

/-- info: 'ProofIndexCert.SmtRewriteLower.nat_sub_lower_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.SmtRewriteLower.nat_sub_lower_exact

/-- info: 'ProofIndexCert.SmtRewriteLower.nat_sub_add_cancel_guarded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.SmtRewriteLower.nat_sub_add_cancel_guarded

/-- info: 'ProofIndexCert.SmtRewriteLower.uint32_add_lower_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.SmtRewriteLower.uint32_add_lower_exact

/-- info: 'ProofIndexCert.SmtRewriteLower.smtlink_refutation_soundness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.SmtRewriteLower.smtlink_refutation_soundness

/-- info: 'ProofIndexCert.SmtRewriteLower.bug2a_dropped_nat_truncation_counterexample' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.SmtRewriteLower.bug2a_dropped_nat_truncation_counterexample

/-- info: 'ProofIndexCert.SmtRewriteLower.bug2b_dropped_uint32_wraparound_counterexample' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.SmtRewriteLower.bug2b_dropped_uint32_wraparound_counterexample

/-- info: 'ProofIndexCert.RepoDAGAlignment.strictTopoOrder_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RepoDAGAlignment.strictTopoOrder_acyclic

/-- info: 'ProofIndexCert.RepoDAGAlignment.frozen_upstream_preservation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RepoDAGAlignment.frozen_upstream_preservation

/-- info: 'ProofIndexCert.RepoDAGAlignment.bug3a_spec_weakening_false_imp_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RepoDAGAlignment.bug3a_spec_weakening_false_imp_refuted

/-- info: 'ProofIndexCert.RepoDAGAlignment.bug3b_upstream_hash_drift_refuted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.RepoDAGAlignment.bug3b_upstream_hash_drift_refuted

/-- info: 'ProofIndexCert.AntiVacuityGuard.certified_verdict_excludes_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.AntiVacuityGuard.certified_verdict_excludes_false

/-- info: 'ProofIndexCert.AntiVacuityGuard.bug4_contradictory_hyp_unsat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.AntiVacuityGuard.bug4_contradictory_hyp_unsat

/-- info: 'ProofIndexCert.Golden.golden_all_pair_cases_verified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofIndexCert.Golden.golden_all_pair_cases_verified

end ProofIndexCert.Challenge
