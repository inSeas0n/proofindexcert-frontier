/-!
# ProofIndexCert.SmtRewriteLower — Law PI2: Smtlink-3 Rewrite-Driven SMT-LIB Lowering

Formalizes `ProofIndexCert` Law `PI2` (`arXiv:2612.05749`):
- Explicit domain guards for Lean `Nat` saturating subtraction (`b ≤ a`), `UInt32` modular
  addition (`x + y < 2^32`), and division (`b ≠ 0 ∧ a % b = 0`)
- Refutation-preserving rewrite chain soundness: if `H_type` guards the lowering `src ↔ smt`
  and `UNSAT(H_type ∧ ¬ smt)`, then `H_type → src` holds in source semantics
- Concrete kernel-checked counterexamples refuting unguarded lowerings:
  - `BUG2a`: `Nat` truncation `(0 - 1) + 1 ≠ 0`
  - `BUG2b`: `UInt32` wraparound `(1 + 4294967295) % 2^32 = 0 ≠ 4294967296`
  - `BUG2c`: dropped division guard `(1 / 0) * 0 ≠ 1`.

Strictly Pure-`Init` Lean 4.37.0 (zero Mathlib, zero `Classical.choice`).
-/

namespace ProofIndexCert.SmtRewriteLower

/-- `2^32 = 4294967296` modulus for 32-bit unsigned arithmetic. -/
def u32Mod : Nat := 4294967296

/-- Lean `Nat` saturating subtraction model. -/
def subNat (a b : Nat) : Nat := a - b

/-- 32-bit unsigned wrapping addition model. -/
def addU32 (x y : Nat) : Nat := (x + y) % u32Mod

/-- Explicit `Smtlink 3` domain guard for lowering `Nat` subtraction to unbounded `Int`. -/
def natSubGuard (a b : Nat) : Prop := b ≤ a

/-- Explicit `Smtlink 3` bitwidth guard for lowering `UInt32` addition to unbounded `Int`. -/
def u32AddGuard (x y : Nat) : Prop := x < u32Mod ∧ y < u32Mod ∧ x + y < u32Mod

/-- Explicit `Smtlink 3` precondition for exact integer division cancellation. -/
def natDivExactGuard (a b : Nat) : Prop := b ≠ 0 ∧ a % b = 0

/-- A certified `Smtlink 3` lowering step over input domain `α` carrying its explicit
    guard predicate `guard`, source validity `src`, lowered SMT validity `smt`, and
    machine-checked equivalence under `guard`. -/
structure CertifiedLowering (α : Type) where
  guard : α → Prop
  src : α → Bool
  smt : α → Bool
  sound : ∀ x, guard x → src x = smt x

/-- Boolean refutation condition: `UNSAT(guard ∧ ¬ smt)`. -/
def smtNegRefuted {α : Type} (guard : α → Prop) (smt : α → Bool) : Prop :=
  ∀ x, ¬ (guard x ∧ smt x = false)

/-! ## Core PI2 Theorems (Strictly Constructive, 0 `Classical.choice`) -/

/-- T3.1 (`PI2a` Subtraction Lift): Under `b ≤ a`, `Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b`. -/
theorem nat_sub_lower_exact {a b : Nat} (h : natSubGuard a b) :
    Int.ofNat (subNat a b) = Int.ofNat a - Int.ofNat b := by
  exact Int.ofNat_sub h

/-- T3.2 (`PI2a` Cancellation): Under `b ≤ a`, saturating `(a - b) + b = a` matches `Int`. -/
theorem nat_sub_add_cancel_guarded {a b : Nat} (h : natSubGuard a b) :
    subNat a b + b = a :=
  Nat.sub_add_cancel h

/-- T3.3 (`PI2b` Bitwidth Exactness): Under `x + y < 2^32`, `UInt32` addition equals exact `Nat` addition. -/
theorem uint32_add_lower_exact {x y : Nat} (h : u32AddGuard x y) :
    addU32 x y = x + y :=
  Nat.mod_eq_of_lt h.2.2

/-- T3.4 (`PI2b` Monotonicity): Under `x + y < 2^32`, `UInt32` addition never wraps below `x`. -/
theorem uint32_add_monotone_guarded {x y : Nat} (h : u32AddGuard x y) :
    x ≤ addU32 x y := by
  rw [uint32_add_lower_exact h]
  exact Nat.le_add_right x y

/-- T3.5 (`PI2c` Division Guard): Under `b ≠ 0 ∧ a % b = 0`, `(a / b) * b = a`. -/
theorem nat_div_mul_guarded {a b : Nat} (h : natDivExactGuard a b) :
    (a / b) * b = a := by
  have hdiv := Nat.div_add_mod a b
  rw [h.2, Nat.add_zero, Nat.mul_comm] at hdiv
  exact hdiv

/-- T3.6 (`PI2` Master Refutation Soundness): If a certified lowering proves `guard x → src x = smt x`
    and the SMT solver refutes `guard x ∧ smt x = false`, then `src x = true` for all guarded `x`. -/
theorem smtlink_refutation_soundness {α : Type} (L : CertifiedLowering α)
    (href : smtNegRefuted L.guard L.smt) :
    ∀ x, L.guard x → L.src x = true := by
  intro x hg
  rw [L.sound x hg]
  cases hval : L.smt x with
  | true => rfl
  | false => exact False.elim (href x ⟨hg, hval⟩)

/-- T3.7 (`PI2` Rewrite Chain Composition): Composing two certified lowering steps preserves
    soundness under the conjoined guard `L1.guard ∧ L2.guard`. -/
theorem smtlink_chain_trans {α : Type} (L1 L2 : CertifiedLowering α)
    (hlink : ∀ x, L1.guard x → L2.guard x → L1.smt x = L2.src x) :
    ∀ x, (L1.guard x ∧ L2.guard x) → L1.src x = L2.smt x := by
  intro x ⟨hg1, hg2⟩
  rw [L1.sound x hg1, hlink x hg1 hg2, L2.sound x hg2]

/-- T3.8 (`BUG2a` Refutation): Dropping `b ≤ a` falsifies `(a - b) + b = a` at `na = 0, nb = 1`. -/
theorem bug2a_dropped_nat_truncation_counterexample :
    ∃ na nb : Nat, subNat na nb + nb ≠ na :=
  ⟨0, 1, by decide⟩

/-- T3.9 (`BUG2b` Refutation): Dropping `x + y < 2^32` falsifies `addU32 x y = x + y` and
    `x ≤ addU32 x y` at `bx = 1, by = 4294967295`. -/
theorem bug2b_dropped_uint32_wraparound_counterexample :
    ∃ bx by_ : Nat,
      bx < u32Mod ∧ by_ < u32Mod ∧
      addU32 bx by_ ≠ bx + by_ ∧ addU32 bx by_ < bx :=
  ⟨1, 4294967295, by decide, by decide, by decide, by decide⟩

/-- T3.10 (`BUG2c` Refutation): Dropping `b ≠ 0` falsifies `(a / b) * b = a` at `a = 1, b = 0`. -/
theorem bug2c_dropped_div_zero_counterexample :
    ∃ a b : Nat, (a / b) * b ≠ a :=
  ⟨1, 0, by decide⟩

end ProofIndexCert.SmtRewriteLower
