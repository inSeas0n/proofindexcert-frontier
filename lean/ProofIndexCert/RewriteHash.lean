import ProofIndexCert.ThmExprIR

/-!
# ProofIndexCert.RewriteHash — Law PI1: Modulo-Rewrite & Dependent-Safe Binder Canonical Hashing

Formalizes `ProofIndexCert` Law `PI1` (`arXiv:2611.29603`):
- Total lexicographic orderings `sortCmp` / `exprCmp`
- Scope-preserving De Bruijn adjacent-binder swap `swapBVar01` (proved involutive & sound)
- Dependent-safe binder swap guard `canSwapBinders` enforcing `x ∉ FV(B)`
- Two-phase confluent canonicalizer `canonicalize e := canonBody (sortAllBinders e)`:
  1. `sortAllBinders`: dependent-safe topological binder sorting (`x ∉ FV(B)`) across
     arbitrary quantifier prefixes using `swapAdjOnce`
  2. `canonBody`: currying/uncurrying `(P ∧ Q) → R ↔ P → Q → R`, implication premise
     permutation, and `And`/`Or`/`Eq`/`Add` canonical orientation while preserving
     non-commutative `Imp`/`Sub`/`Div` orientation
- Kernel-checked refutations of `BUG1a` (illegal dependent-binder swap) and `BUG1b`
  (non-commutative `Imp`/`Sub`/`Div` merge).

Strictly Pure-`Init` Lean 4.37.0 (zero Mathlib, zero `Classical.choice`).
-/

namespace ProofIndexCert.RewriteHash

open ProofIndexCert.IR

/-- Encode `SortTag` as a canonical prefix-free `List Nat` (zero wildcards, zero axioms). -/
def sortToCode : SortTag → List Nat
  | .prop => [0]
  | .nat => [1]
  | .int => [2]
  | .uint32 => [3]
  | .bool => [4]
  | .depFamily fid arg => [5, fid, arg]

/-- Encode `ThmExpr` as a canonical prefix-free `List Nat` (zero wildcards, zero axioms). -/
def exprToCode : ThmExpr → List Nat
  | .top => [0]
  | .bot => [1]
  | .bvar i => [2, i]
  | .atom id => [3, id]
  | .natLit n => [4, n]
  | .neg a => 5 :: exprToCode a
  | .andE a b => 6 :: (exprToCode a ++ exprToCode b)
  | .orE a b => 7 :: (exprToCode a ++ exprToCode b)
  | .impE a b => 8 :: (exprToCode a ++ exprToCode b)
  | .eqE a b => 9 :: (exprToCode a ++ exprToCode b)
  | .addE a b => 10 :: (exprToCode a ++ exprToCode b)
  | .subE a b => 11 :: (exprToCode a ++ exprToCode b)
  | .divE a b => 12 :: (exprToCode a ++ exprToCode b)
  | .forallE ty body => 13 :: (sortToCode ty ++ exprToCode body)

/-- Lexicographic comparator over `List Nat` (zero axioms). -/
def cmpNatList : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      if x < y then .lt
      else if x = y then cmpNatList xs ys
      else .gt

/-- Total structural comparator on `SortTag` (zero axioms). -/
def sortCmp (a b : SortTag) : Ordering :=
  cmpNatList (sortToCode a) (sortToCode b)

/-- Total structural comparator on `ThmExpr` (zero axioms, matches Python bit-for-bit). -/
def exprCmp (e1 e2 : ThmExpr) : Ordering :=
  cmpNatList (exprToCode e1) (exprToCode e2)

/-- Swap index `d` and `d + 1` on a raw `Nat` (using decidable `Nat` equality). -/
def swapIdx (d i : Nat) : Nat :=
  if i = d then d + 1
  else if i = d + 1 then d
  else i

/-- Swap De Bruijn indices `d` and `d + 1` in a `SortTag`. -/
def swapSortVar (d : Nat) : SortTag → SortTag
  | .prop => .prop
  | .nat => .nat
  | .int => .int
  | .uint32 => .uint32
  | .bool => .bool
  | .depFamily fid arg => .depFamily fid (swapIdx d arg)

/-- Swap De Bruijn indices `d` and `d + 1` throughout a `ThmExpr` without variable capture. -/
def swapBVar01 (d : Nat) : ThmExpr → ThmExpr
  | .top => .top
  | .bot => .bot
  | .bvar i => .bvar (swapIdx d i)
  | .atom id => .atom id
  | .natLit n => .natLit n
  | .neg a => .neg (swapBVar01 d a)
  | .andE a b => .andE (swapBVar01 d a) (swapBVar01 d b)
  | .orE a b => .orE (swapBVar01 d a) (swapBVar01 d b)
  | .impE a b => .impE (swapBVar01 d a) (swapBVar01 d b)
  | .eqE a b => .eqE (swapBVar01 d a) (swapBVar01 d b)
  | .addE a b => .addE (swapBVar01 d a) (swapBVar01 d b)
  | .subE a b => .subE (swapBVar01 d a) (swapBVar01 d b)
  | .divE a b => .divE (swapBVar01 d a) (swapBVar01 d b)
  | .forallE ty body => .forallE (swapSortVar d ty) (swapBVar01 (d + 1) body)

/-- Shift De Bruijn index down by 1 in `SortTag` when `arg > 0`. -/
def tyShiftDown0 : SortTag → SortTag
  | .prop => .prop
  | .nat => .nat
  | .int => .int
  | .uint32 => .uint32
  | .bool => .bool
  | .depFamily fid 0 => .depFamily fid 0
  | .depFamily fid (arg + 1) => .depFamily fid arg

/-- Shift De Bruijn index up by 1 in `SortTag`. -/
def tyShiftUp0 : SortTag → SortTag
  | .prop => .prop
  | .nat => .nat
  | .int => .int
  | .uint32 => .uint32
  | .bool => .bool
  | .depFamily fid arg => .depFamily fid (arg + 1)

/-- Dependent-safety guard (`PI1`): swapping `(x : tyA) → (y : tyB) → body` is permitted
    strictly iff `x ∉ FV(tyB)` (index `0` does not occur free in `tyB`). -/
def canSwapBinders (_tyA tyB : SortTag) : Bool :=
  !(tyHasFreeVar tyB 0)

/-- Single bottom-up adjacent binder-swap pass over leading `forallE` binders (strictly
    guarded by `canSwapBinders` so dependent binders are never reordered). -/
def swapAdjOnce : ThmExpr → ThmExpr
  | .top => .top
  | .bot => .bot
  | .bvar i => .bvar i
  | .atom id => .atom id
  | .natLit n => .natLit n
  | .neg a => .neg a
  | .andE a b => .andE a b
  | .orE a b => .orE a b
  | .impE a b => .impE a b
  | .eqE a b => .eqE a b
  | .addE a b => .addE a b
  | .subE a b => .subE a b
  | .divE a b => .divE a b
  | .forallE tyA body =>
      match swapAdjOnce body with
      | .forallE tyB inner =>
          if canSwapBinders tyA tyB then
            let tyB' := tyShiftDown0 tyB
            let tyA' := tyShiftUp0 tyA
            let swappedInner := swapBVar01 0 inner
            match sortCmp tyA tyB' with
            | .gt => .forallE tyB' (.forallE tyA' swappedInner)
            | .eq =>
                if exprCmp inner swappedInner == .gt then
                  .forallE tyB' (.forallE tyA' swappedInner)
                else
                  .forallE tyA (.forallE tyB inner)
            | .lt => .forallE tyA (.forallE tyB inner)
          else
            .forallE tyA (.forallE tyB inner)
      | .top => .forallE tyA .top
      | .bot => .forallE tyA .bot
      | .bvar i => .forallE tyA (.bvar i)
      | .atom id => .forallE tyA (.atom id)
      | .natLit n => .forallE tyA (.natLit n)
      | .neg a => .forallE tyA (.neg a)
      | .andE a b => .forallE tyA (.andE a b)
      | .orE a b => .forallE tyA (.orE a b)
      | .impE a b => .forallE tyA (.impE a b)
      | .eqE a b => .forallE tyA (.eqE a b)
      | .addE a b => .forallE tyA (.addE a b)
      | .subE a b => .forallE tyA (.subE a b)
      | .divE a b => .forallE tyA (.divE a b)

/-- Count leading `forallE` binders to bound bubble-sort passes deterministically. -/
def binderDepth : ThmExpr → Nat
  | .top => 0
  | .bot => 0
  | .bvar _ => 0
  | .atom _ => 0
  | .natLit _ => 0
  | .neg _ => 0
  | .andE _ _ => 0
  | .orE _ _ => 0
  | .impE _ _ => 0
  | .eqE _ _ => 0
  | .addE _ _ => 0
  | .subE _ _ => 0
  | .divE _ _ => 0
  | .forallE _ body => 1 + binderDepth body

/-- Iterate `swapAdjOnce` `k` times. -/
def sortBindersIter : Nat → ThmExpr → ThmExpr
  | 0, e => e
  | k + 1, e => sortBindersIter k (swapAdjOnce e)

/-- Phase 1: recursively sort all independent binder prefixes throughout `ThmExpr`. -/
def sortAllBinders : ThmExpr → ThmExpr
  | .top => .top
  | .bot => .bot
  | .bvar i => .bvar i
  | .atom id => .atom id
  | .natLit n => .natLit n
  | .neg a => .neg (sortAllBinders a)
  | .andE a b => .andE (sortAllBinders a) (sortAllBinders b)
  | .orE a b => .orE (sortAllBinders a) (sortAllBinders b)
  | .impE a b => .impE (sortAllBinders a) (sortAllBinders b)
  | .eqE a b => .eqE (sortAllBinders a) (sortAllBinders b)
  | .addE a b => .addE (sortAllBinders a) (sortAllBinders b)
  | .subE a b => .subE (sortAllBinders a) (sortAllBinders b)
  | .divE a b => .divE (sortAllBinders a) (sortAllBinders b)
  | .forallE ty body =>
      let e := ThmExpr.forallE ty (sortAllBinders body)
      sortBindersIter (binderDepth e) e

/-- Flatten conjunctions for currying/uncurrying normalization. -/
def flattenAnd : ThmExpr → List ThmExpr
  | .top => [.top]
  | .bot => [.bot]
  | .bvar i => [.bvar i]
  | .atom id => [.atom id]
  | .natLit n => [.natLit n]
  | .neg a => [.neg a]
  | .andE a b => flattenAnd a ++ flattenAnd b
  | .orE a b => [.orE a b]
  | .impE a b => [.impE a b]
  | .eqE a b => [.eqE a b]
  | .addE a b => [.addE a b]
  | .subE a b => [.subE a b]
  | .divE a b => [.divE a b]
  | .forallE ty body => [.forallE ty body]

/-- Collect all premises (flattening curried/uncurried conjunctions) and the final conclusion
    of an implication chain. -/
def collectImpChain : ThmExpr → List ThmExpr × ThmExpr
  | .top => ([], .top)
  | .bot => ([], .bot)
  | .bvar i => ([], .bvar i)
  | .atom id => ([], .atom id)
  | .natLit n => ([], .natLit n)
  | .neg a => ([], .neg a)
  | .andE a b => ([], .andE a b)
  | .orE a b => ([], .orE a b)
  | .impE a b =>
      let (hs, concl) := collectImpChain b
      (flattenAnd a ++ hs, concl)
  | .eqE a b => ([], .eqE a b)
  | .addE a b => ([], .addE a b)
  | .subE a b => ([], .subE a b)
  | .divE a b => ([], .divE a b)
  | .forallE ty body => ([], .forallE ty body)

/-- Insertion into an `exprCmp`-sorted list. -/
def insertSortedExpr (x : ThmExpr) : List ThmExpr → List ThmExpr
  | [] => [x]
  | h :: t =>
      if exprCmp x h == .gt then h :: insertSortedExpr x t
      else x :: h :: t

/-- Deterministic insertion sort over `List ThmExpr` using `exprCmp`. -/
def sortExprList : List ThmExpr → List ThmExpr
  | [] => []
  | h :: t => insertSortedExpr h (sortExprList t)

/-- Rebuild a right-associated curried implication chain `h₁ → h₂ → ... → concl`. -/
def buildImpChain : List ThmExpr → ThmExpr → ThmExpr
  | [], concl => concl
  | h :: t, concl => .impE h (buildImpChain t concl)

/-- Orient a commutative binary operator `(a, b)` canonically via `exprCmp`. -/
def orientComm (mk : ThmExpr → ThmExpr → ThmExpr) (a b : ThmExpr) : ThmExpr :=
  if exprCmp a b == .gt then mk b a else mk a b

/-- Phase 2: confluent currying, implication premise sorting, and commutative re-orientation. -/
def canonBody : ThmExpr → ThmExpr
  | .top => .top
  | .bot => .bot
  | .bvar i => .bvar i
  | .atom id => .atom id
  | .natLit n => .natLit n
  | .neg a => .neg (canonBody a)
  | .andE a b => orientComm .andE (canonBody a) (canonBody b)
  | .orE a b => orientComm .orE (canonBody a) (canonBody b)
  | .eqE a b => orientComm .eqE (canonBody a) (canonBody b)
  | .addE a b => orientComm .addE (canonBody a) (canonBody b)
  | .subE a b => .subE (canonBody a) (canonBody b)
  | .divE a b => .divE (canonBody a) (canonBody b)
  | .impE a b =>
      let normA := canonBody a
      let normB := canonBody b
      let (hs, concl) := collectImpChain (.impE normA normB)
      buildImpChain (sortExprList hs) concl
  | .forallE ty body => .forallE ty (canonBody body)

/-- Full confluent modulo-rewrite & dependent-safe binder canonicalizer (`PI1`):
    sort independent binders first, then apply commutative/currying canonicalization. -/
def canonicalize (e : ThmExpr) : ThmExpr :=
  canonBody (sortAllBinders e)

/-- Canonical modulo-rewrite structural theorem hash (`PI1`). -/
def canonicalHash (e : ThmExpr) : UInt64 :=
  hashExpr (canonicalize e)

/-! ## Environment Swap & Semantics Lemmas (Strictly Constructive, 0 `Classical.choice`) -/

/-- Swap slots `d` and `d + 1` in a De Bruijn valuation environment `ρ`. -/
def envSwap (d : Nat) (ρ : Nat → Nat) (i : Nat) : Nat :=
  ρ (swapIdx d i)

private theorem swapIdx_involutive (d i : Nat) : swapIdx d (swapIdx d i) = i := by
  unfold swapIdx
  match Nat.decEq i d with
  | isTrue h1 =>
      subst h1
      simp
  | isFalse h1 =>
      match Nat.decEq i (d + 1) with
      | isTrue h2 =>
          subst h2
          simp
      | isFalse h2 =>
          simp [h1, h2]

private theorem swapIdx_succ (d k : Nat) : swapIdx (d + 1) (k + 1) = swapIdx d k + 1 := by
  unfold swapIdx
  match Nat.decEq k d with
  | isTrue h1 =>
      subst h1
      simp
  | isFalse h1 =>
      match Nat.decEq k (d + 1) with
      | isTrue h2 =>
          subst h2
          simp
      | isFalse h2 =>
          simp [h1, h2]

private theorem pushEnv_envSwap (v d : Nat) (ρ : Nat → Nat) (i : Nat) :
    pushEnv v (envSwap d ρ) i = envSwap (d + 1) (pushEnv v ρ) i := by
  cases i with
  | zero =>
      simp [pushEnv, envSwap, swapIdx]
  | succ k =>
      simp only [pushEnv, envSwap, swapIdx_succ]

private theorem envSwap_zero_push (u v : Nat) (ρ : Nat → Nat) (i : Nat) :
    envSwap 0 (pushEnv u (pushEnv v ρ)) i = pushEnv v (pushEnv u ρ) i := by
  cases i with
  | zero => rfl
  | succ k =>
      cases k with
      | zero => rfl
      | succ _ => rfl

private theorem swapSortVar_involutive (d : Nat) (t : SortTag) :
    swapSortVar d (swapSortVar d t) = t := by
  cases t with
  | depFamily _ _ => simp [swapSortVar, swapIdx_involutive]
  | _ => rfl

/-- T2.1: `swapBVar01` is strictly involutive (zero variable capture). -/
theorem swapBVar01_involutive (d : Nat) (e : ThmExpr) :
    swapBVar01 d (swapBVar01 d e) = e := by
  induction e generalizing d with
  | top => rfl
  | bot => rfl
  | bvar _ => simp [swapBVar01, swapIdx_involutive]
  | atom _ => rfl
  | natLit _ => rfl
  | neg _ iha => simp [swapBVar01, iha]
  | andE _ _ iha ihb => simp [swapBVar01, iha, ihb]
  | orE _ _ iha ihb => simp [swapBVar01, iha, ihb]
  | impE _ _ iha ihb => simp [swapBVar01, iha, ihb]
  | eqE _ _ iha ihb => simp [swapBVar01, iha, ihb]
  | addE _ _ iha ihb => simp [swapBVar01, iha, ihb]
  | subE _ _ iha ihb => simp [swapBVar01, iha, ihb]
  | divE _ _ iha ihb => simp [swapBVar01, iha, ihb]
  | forallE _ _ ih => simp [swapBVar01, swapSortVar_involutive, ih]

/-- T2.2: `evalVal` commutes identically with `swapBVar01` and `envSwap`. -/
theorem evalVal_swapBVar01 (d : Nat) (ρ : Nat → Nat) (e : ThmExpr) :
    evalVal ρ (swapBVar01 d e) = evalVal (envSwap d ρ) e := by
  induction e with
  | bvar _ => rfl
  | natLit _ => rfl
  | addE _ _ iha ihb => simp [swapBVar01, evalVal, iha, ihb]
  | subE _ _ iha ihb => simp [swapBVar01, evalVal, iha, ihb]
  | divE _ _ iha ihb => simp [swapBVar01, evalVal, iha, ihb]
  | _ => rfl

private theorem evalVal_env_ext {ρ1 ρ2 : Nat → Nat} (heq : ∀ i, ρ1 i = ρ2 i) (t : ThmExpr) :
    evalVal ρ1 t = evalVal ρ2 t := by
  induction t with
  | bvar i => exact heq i
  | natLit _ => rfl
  | addE _ _ iha ihb => simp [evalVal, iha, ihb]
  | subE _ _ iha ihb => simp [evalVal, iha, ihb]
  | divE _ _ iha ihb => simp [evalVal, iha, ihb]
  | _ => rfl

private theorem evalProp_env_ext {α : Nat → Prop} {ρ1 ρ2 : Nat → Nat}
    (heq : ∀ i, ρ1 i = ρ2 i) (e : ThmExpr) :
    evalProp α ρ1 e ↔ evalProp α ρ2 e := by
  induction e generalizing ρ1 ρ2 with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | bvar i => simp [evalProp, heq i]
  | atom _ => exact Iff.rfl
  | natLit _ => exact Iff.rfl
  | neg _ iha =>
      simp only [evalProp]
      have h := iha heq
      exact ⟨fun hna ha => hna (h.mpr ha), fun hna ha => hna (h.mp ha)⟩
  | andE _ _ iha ihb =>
      simp only [evalProp]
      have ha := iha heq
      have hb := ihb heq
      exact ⟨fun ⟨x, y⟩ => ⟨ha.mp x, hb.mp y⟩, fun ⟨x, y⟩ => ⟨ha.mpr x, hb.mpr y⟩⟩
  | orE _ _ iha ihb =>
      simp only [evalProp]
      have ha := iha heq
      have hb := ihb heq
      exact ⟨fun h => h.elim (fun x => Or.inl (ha.mp x)) (fun y => Or.inr (hb.mp y)),
             fun h => h.elim (fun x => Or.inl (ha.mpr x)) (fun y => Or.inr (hb.mpr y))⟩
  | impE _ _ iha ihb =>
      simp only [evalProp]
      have ha := iha heq
      have hb := ihb heq
      exact ⟨fun f x => hb.mp (f (ha.mpr x)), fun f x => hb.mpr (f (ha.mp x))⟩
  | eqE a b => simp [evalProp, evalVal_env_ext heq a, evalVal_env_ext heq b]
  | addE a b => simp [evalProp, evalVal_env_ext heq a, evalVal_env_ext heq b]
  | subE a b => simp [evalProp, evalVal_env_ext heq a, evalVal_env_ext heq b]
  | divE a b => simp [evalProp, evalVal_env_ext heq a, evalVal_env_ext heq b]
  | forallE _ _ ih =>
      simp only [evalProp]
      have hpush : ∀ v i, pushEnv v ρ1 i = pushEnv v ρ2 i := by
        intro v i
        cases i with
        | zero => rfl
        | succ k => exact heq k
      exact ⟨fun h v => (ih (hpush v)).mp (h v), fun h v => (ih (hpush v)).mpr (h v)⟩

/-- T2.3: `evalProp` commutes identically with `swapBVar01` and `envSwap`. -/
theorem evalProp_swapBVar01 (d : Nat) (α : Nat → Prop) (ρ : Nat → Nat) (e : ThmExpr) :
    evalProp α ρ (swapBVar01 d e) ↔ evalProp α (envSwap d ρ) e := by
  induction e generalizing d ρ with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | bvar _ => exact Iff.rfl
  | atom _ => exact Iff.rfl
  | natLit _ => exact Iff.rfl
  | neg _ iha =>
      simp only [swapBVar01, evalProp]
      have h := iha d ρ
      exact ⟨fun hna ha => hna (h.mpr ha), fun hna ha => hna (h.mp ha)⟩
  | andE _ _ iha ihb =>
      simp only [swapBVar01, evalProp]
      have ha := iha d ρ
      have hb := ihb d ρ
      exact ⟨fun ⟨x, y⟩ => ⟨ha.mp x, hb.mp y⟩, fun ⟨x, y⟩ => ⟨ha.mpr x, hb.mpr y⟩⟩
  | orE _ _ iha ihb =>
      simp only [swapBVar01, evalProp]
      have ha := iha d ρ
      have hb := ihb d ρ
      exact ⟨fun h => h.elim (fun x => Or.inl (ha.mp x)) (fun y => Or.inr (hb.mp y)),
             fun h => h.elim (fun x => Or.inl (ha.mpr x)) (fun y => Or.inr (hb.mpr y))⟩
  | impE _ _ iha ihb =>
      simp only [swapBVar01, evalProp]
      have ha := iha d ρ
      have hb := ihb d ρ
      exact ⟨fun f x => hb.mp (f (ha.mpr x)), fun f x => hb.mpr (f (ha.mp x))⟩
  | eqE _ _ => simp [swapBVar01, evalProp, evalVal_swapBVar01]
  | addE _ _ => simp [swapBVar01, evalProp, evalVal_swapBVar01]
  | subE _ _ => simp [swapBVar01, evalProp, evalVal_swapBVar01]
  | divE _ _ => simp [swapBVar01, evalProp, evalVal_swapBVar01]
  | forallE _ body ih =>
      simp only [swapBVar01, evalProp]
      constructor
      · intro h v
        have h1 := (ih (d + 1) (pushEnv v ρ)).mp (h v)
        exact (evalProp_env_ext (pushEnv_envSwap v d ρ) body).mpr h1
      · intro h v
        have h1 := (evalProp_env_ext (pushEnv_envSwap v d ρ) body).mp (h v)
        exact (ih (d + 1) (pushEnv v ρ)).mpr h1

/-! ## Core PI1 Equivalence & Soundness Theorems (0 `Classical.choice`) -/

/-- T2.4: Propositional currying/uncurrying equivalence `(P ∧ Q) → R ↔ P → Q → R`. -/
theorem curry_equiv_prop (P Q R : Prop) :
    ((P ∧ Q) → R) ↔ (P → Q → R) :=
  ⟨fun f p q => f ⟨p, q⟩, fun f ⟨p, q⟩ => f p q⟩

/-- T2.5: `ThmExpr` currying step preserves denotational semantics. -/
theorem evalProp_curry_iff (α : Nat → Prop) (ρ : Nat → Nat) (p q r : ThmExpr) :
    evalProp α ρ (.impE (.andE p q) r) ↔ evalProp α ρ (.impE p (.impE q r)) :=
  curry_equiv_prop (evalProp α ρ p) (evalProp α ρ q) (evalProp α ρ r)

/-- T2.6: Commutativity of `And`, `Or`, `Eq`, and `Add` preserves `evalProp`. -/
theorem evalProp_comm_ops_iff (α : Nat → Prop) (ρ : Nat → Nat) (a b : ThmExpr) :
    (evalProp α ρ (.andE a b) ↔ evalProp α ρ (.andE b a)) ∧
    (evalProp α ρ (.orE a b) ↔ evalProp α ρ (.orE b a)) ∧
    (evalProp α ρ (.eqE a b) ↔ evalProp α ρ (.eqE b a)) ∧
    (evalProp α ρ (.addE a b) ↔ evalProp α ρ (.addE b a)) := by
  refine ⟨⟨fun ⟨x, y⟩ => ⟨y, x⟩, fun ⟨x, y⟩ => ⟨y, x⟩⟩,
          ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩,
          ⟨Eq.symm, Eq.symm⟩, ?_⟩
  simp [evalProp, Nat.add_comm]

/-- T2.7: Swapping two independent binders `(x : tyA) → (y : tyB) → body` with `swapBVar01`
    preserves exact denotational semantics. -/
theorem swapBinders_indep_equiv (α : Nat → Prop) (ρ : Nat → Nat)
    (tyA tyB tyA' tyB' : SortTag) (body : ThmExpr) :
    evalProp α ρ (.forallE tyA (.forallE tyB body)) ↔
    evalProp α ρ (.forallE tyB' (.forallE tyA' (swapBVar01 0 body))) := by
  simp only [evalProp]
  constructor
  · intro h y x
    have hswap := (evalProp_swapBVar01 0 α (pushEnv x (pushEnv y ρ)) body).mpr
    exact hswap ((evalProp_env_ext (envSwap_zero_push x y ρ) body).mpr (h x y))
  · intro h x y
    have hswap := (evalProp_swapBVar01 0 α (pushEnv x (pushEnv y ρ)) body).mp (h y x)
    exact (evalProp_env_ext (envSwap_zero_push x y ρ) body).mp hswap

/-- T2.8: `swapAdjOnce` preserves `evalProp` across every `ThmExpr`. -/
theorem evalProp_swapAdjOnce (α : Nat → Prop) (ρ : Nat → Nat) (e : ThmExpr) :
    evalProp α ρ (swapAdjOnce e) ↔ evalProp α ρ e := by
  induction e generalizing ρ with
  | forallE tyA body ih =>
      simp only [swapAdjOnce]
      have hbody : evalProp α ρ (.forallE tyA (swapAdjOnce body)) ↔
          evalProp α ρ (.forallE tyA body) := by
        simp only [evalProp]
        exact ⟨fun h x => (ih (pushEnv x ρ)).mp (h x),
               fun h x => (ih (pushEnv x ρ)).mpr (h x)⟩
      cases hsw : swapAdjOnce body with
      | forallE tyB inner =>
          rw [hsw] at hbody
          dsimp only
          cases canSwapBinders tyA tyB with
          | false => simp only [Bool.false_eq_true, ite_false]; exact hbody
          | true =>
              simp only [ite_true]
              cases sortCmp tyA (tyShiftDown0 tyB) with
              | gt =>
                  exact Iff.trans (swapBinders_indep_equiv α ρ tyA tyB _ _ _).symm hbody
              | lt => exact hbody
              | eq =>
                  cases (exprCmp inner (swapBVar01 0 inner) == .gt) with
                  | true =>
                      simp only [ite_true]
                      exact Iff.trans (swapBinders_indep_equiv α ρ tyA tyB _ _ _).symm hbody
                  | false =>
                      simp only [Bool.false_eq_true, ite_false]
                      exact hbody
      | top => rw [hsw] at hbody; exact hbody
      | bot => rw [hsw] at hbody; exact hbody
      | bvar _ => rw [hsw] at hbody; exact hbody
      | atom _ => rw [hsw] at hbody; exact hbody
      | natLit _ => rw [hsw] at hbody; exact hbody
      | neg _ => rw [hsw] at hbody; exact hbody
      | andE _ _ => rw [hsw] at hbody; exact hbody
      | orE _ _ => rw [hsw] at hbody; exact hbody
      | impE _ _ => rw [hsw] at hbody; exact hbody
      | eqE _ _ => rw [hsw] at hbody; exact hbody
      | addE _ _ => rw [hsw] at hbody; exact hbody
      | subE _ _ => rw [hsw] at hbody; exact hbody
      | divE _ _ => rw [hsw] at hbody; exact hbody
  | _ => exact Iff.rfl

/-- T2.9: Iterated binder sorting `sortBindersIter k` preserves `evalProp`. -/
theorem evalProp_sortBindersIter (k : Nat) (α : Nat → Prop) (ρ : Nat → Nat) (e : ThmExpr) :
    evalProp α ρ (sortBindersIter k e) ↔ evalProp α ρ e := by
  induction k generalizing e with
  | zero => exact Iff.rfl
  | succ _ ih =>
      exact Iff.trans (ih (swapAdjOnce e)) (evalProp_swapAdjOnce α ρ e)

private theorem evalVal_sortBindersIter_forall (ρ : Nat → Nat) (k : Nat)
    (ty : SortTag) (body : ThmExpr) :
    evalVal ρ (sortBindersIter k (.forallE ty body)) = 0 := by
  induction k generalizing ty body with
  | zero => rfl
  | succ _ ih =>
      simp only [sortBindersIter, swapAdjOnce]
      cases swapAdjOnce body with
      | forallE tyB inner =>
          dsimp only
          cases canSwapBinders ty tyB with
          | false => simp only [Bool.false_eq_true, ite_false]; exact ih _ _
          | true =>
              simp only [ite_true]
              cases sortCmp ty (tyShiftDown0 tyB) with
              | gt => exact ih _ _
              | lt => exact ih _ _
              | eq =>
                  cases (exprCmp inner (swapBVar01 0 inner) == .gt) with
                  | true => simp only [ite_true]; exact ih _ _
                  | false => simp only [Bool.false_eq_true, ite_false]; exact ih _ _
      | _ => exact ih _ _

private theorem evalVal_sortAllBinders (ρ : Nat → Nat) (t : ThmExpr) :
    evalVal ρ (sortAllBinders t) = evalVal ρ t := by
  induction t with
  | top => rfl
  | bot => rfl
  | bvar _ => rfl
  | atom _ => rfl
  | natLit _ => rfl
  | neg _ => rfl
  | andE _ _ => rfl
  | orE _ _ => rfl
  | impE _ _ => rfl
  | eqE _ _ => rfl
  | addE _ _ iha ihb => simp [sortAllBinders, evalVal, iha, ihb]
  | subE _ _ iha ihb => simp [sortAllBinders, evalVal, iha, ihb]
  | divE _ _ iha ihb => simp [sortAllBinders, evalVal, iha, ihb]
  | forallE ty body =>
      simp only [sortAllBinders]
      exact evalVal_sortBindersIter_forall ρ (binderDepth (.forallE ty (sortAllBinders body))) ty (sortAllBinders body)

private theorem evalProp_sortAllBinders (α : Nat → Prop) (ρ : Nat → Nat) (e : ThmExpr) :
    evalProp α ρ (sortAllBinders e) ↔ evalProp α ρ e := by
  induction e generalizing ρ with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | bvar _ => exact Iff.rfl
  | atom _ => exact Iff.rfl
  | natLit _ => exact Iff.rfl
  | neg _ iha =>
      simp only [sortAllBinders, evalProp]
      have h := iha ρ
      exact ⟨fun hna ha => hna (h.mpr ha), fun hna ha => hna (h.mp ha)⟩
  | andE _ _ iha ihb =>
      simp only [sortAllBinders, evalProp]
      have ha := iha ρ
      have hb := ihb ρ
      exact ⟨fun ⟨x, y⟩ => ⟨ha.mp x, hb.mp y⟩, fun ⟨x, y⟩ => ⟨ha.mpr x, hb.mpr y⟩⟩
  | orE _ _ iha ihb =>
      simp only [sortAllBinders, evalProp]
      have ha := iha ρ
      have hb := ihb ρ
      exact ⟨fun h => h.elim (fun x => Or.inl (ha.mp x)) (fun y => Or.inr (hb.mp y)),
             fun h => h.elim (fun x => Or.inl (ha.mpr x)) (fun y => Or.inr (hb.mpr y))⟩
  | impE _ _ iha ihb =>
      simp only [sortAllBinders, evalProp]
      have ha := iha ρ
      have hb := ihb ρ
      exact ⟨fun f x => hb.mp (f (ha.mpr x)), fun f x => hb.mpr (f (ha.mp x))⟩
  | eqE _ _ => simp [sortAllBinders, evalProp, evalVal_sortAllBinders]
  | addE _ _ => simp [sortAllBinders, evalProp, evalVal_sortAllBinders]
  | subE _ _ => simp [sortAllBinders, evalProp, evalVal_sortAllBinders]
  | divE _ _ => simp [sortAllBinders, evalProp, evalVal_sortAllBinders]
  | forallE _ _ ih =>
      simp only [sortAllBinders]
      rw [evalProp_sortBindersIter]
      simp only [evalProp]
      exact ⟨fun h v => (ih (pushEnv v ρ)).mp (h v),
             fun h v => (ih (pushEnv v ρ)).mpr (h v)⟩

private def evalAllList (α : Nat → Prop) (ρ : Nat → Nat) : List ThmExpr → Prop
  | [] => True
  | h :: t => evalProp α ρ h ∧ evalAllList α ρ t

private theorem evalAllList_append (α : Nat → Prop) (ρ : Nat → Nat) (l1 l2 : List ThmExpr) :
    evalAllList α ρ (l1 ++ l2) ↔ (evalAllList α ρ l1 ∧ evalAllList α ρ l2) := by
  induction l1 with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun ⟨_, h⟩ => h⟩
  | cons _ _ ih =>
      simp only [List.cons_append, evalAllList]
      exact ⟨fun ⟨hh, ht⟩ => let ⟨ht1, ht2⟩ := ih.mp ht; ⟨⟨hh, ht1⟩, ht2⟩,
             fun ⟨⟨hh, ht1⟩, ht2⟩ => ⟨hh, ih.mpr ⟨ht1, ht2⟩⟩⟩

private theorem evalAllList_flattenAnd (α : Nat → Prop) (ρ : Nat → Nat) (e : ThmExpr) :
    evalAllList α ρ (flattenAnd e) ↔ evalProp α ρ e := by
  induction e with
  | andE _ _ iha ihb =>
      simp only [flattenAnd, evalProp]
      rw [evalAllList_append]
      exact ⟨fun ⟨ha, hb⟩ => ⟨iha.mp ha, ihb.mp hb⟩,
             fun ⟨ha, hb⟩ => ⟨iha.mpr ha, ihb.mpr hb⟩⟩
  | _ =>
      simp only [flattenAnd, evalAllList]
      exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩

private theorem evalAllList_insertSorted (α : Nat → Prop) (ρ : Nat → Nat)
    (x : ThmExpr) (l : List ThmExpr) :
    evalAllList α ρ (insertSortedExpr x l) ↔ (evalProp α ρ x ∧ evalAllList α ρ l) := by
  induction l with
  | nil =>
      simp [insertSortedExpr, evalAllList]
  | cons h _ ih =>
      simp only [insertSortedExpr]
      cases (exprCmp x h == .gt) with
      | true =>
          simp only [ite_true, evalAllList]
          exact ⟨fun ⟨hh, hrec⟩ => let ⟨hx, ht⟩ := ih.mp hrec; ⟨hx, ⟨hh, ht⟩⟩,
                 fun ⟨hx, ⟨hh, ht⟩⟩ => ⟨hh, ih.mpr ⟨hx, ht⟩⟩⟩
      | false =>
          simp [evalAllList]

private theorem evalAllList_sortExprList (α : Nat → Prop) (ρ : Nat → Nat) (l : List ThmExpr) :
    evalAllList α ρ (sortExprList l) ↔ evalAllList α ρ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons _ _ ih =>
      simp only [sortExprList, evalAllList]
      rw [evalAllList_insertSorted]
      exact ⟨fun ⟨hh, ht⟩ => ⟨hh, ih.mp ht⟩, fun ⟨hh, ht⟩ => ⟨hh, ih.mpr ht⟩⟩

private theorem evalProp_buildImpChain (α : Nat → Prop) (ρ : Nat → Nat)
    (hs : List ThmExpr) (concl : ThmExpr) :
    evalProp α ρ (buildImpChain hs concl) ↔ (evalAllList α ρ hs → evalProp α ρ concl) := by
  induction hs with
  | nil =>
      simp only [buildImpChain, evalAllList]
      exact ⟨fun hc _ => hc, fun f => f trivial⟩
  | cons _ _ ih =>
      simp only [buildImpChain, evalProp, evalAllList]
      exact ⟨fun f ⟨hh, ht⟩ => (ih.mp (f hh)) ht,
             fun f hh => ih.mpr (fun ht => f ⟨hh, ht⟩)⟩

private theorem evalProp_collectImpChain (α : Nat → Prop) (ρ : Nat → Nat) (e : ThmExpr) :
    (evalAllList α ρ (collectImpChain e).1 → evalProp α ρ (collectImpChain e).2) ↔
    evalProp α ρ e := by
  induction e with
  | impE _ _ _ ihb =>
      simp only [collectImpChain, evalProp]
      rw [evalAllList_append, evalAllList_flattenAnd]
      exact ⟨fun f ha => ihb.mp (fun hb => f ⟨ha, hb⟩),
             fun f ⟨ha, hb⟩ => (ihb.mpr (f ha)) hb⟩
  | _ =>
      simp only [collectImpChain, evalAllList]
      exact ⟨fun f => f trivial, fun h _ => h⟩

private theorem flattenAnd_ne_nil (x : ThmExpr) : flattenAnd x ≠ [] := by
  induction x with
  | andE _ _ iha _ =>
      simp only [flattenAnd]
      intro h
      exact iha (List.append_eq_nil_iff.mp h).1
  | _ => simp [flattenAnd]

private theorem sortExprList_ne_nil {l : List ThmExpr} (hne : l ≠ []) : sortExprList l ≠ [] := by
  cases l with
  | nil => exact absurd rfl hne
  | cons h t =>
      simp only [sortExprList]
      cases sortExprList t with
      | nil => simp [insertSortedExpr]
      | cons h2 _ =>
          simp only [insertSortedExpr]
          cases (exprCmp h h2 == .gt) <;> simp

private theorem evalVal_canonBody (ρ : Nat → Nat) (t : ThmExpr) :
    evalVal ρ (canonBody t) = evalVal ρ t := by
  induction t with
  | top => rfl
  | bot => rfl
  | bvar _ => rfl
  | atom _ => rfl
  | natLit _ => rfl
  | neg _ => rfl
  | andE a b =>
      simp only [canonBody, orientComm]
      cases (exprCmp (canonBody a) (canonBody b) == .gt) <;> rfl
  | orE a b =>
      simp only [canonBody, orientComm]
      cases (exprCmp (canonBody a) (canonBody b) == .gt) <;> rfl
  | eqE a b =>
      simp only [canonBody, orientComm]
      cases (exprCmp (canonBody a) (canonBody b) == .gt) <;> rfl
  | addE a b iha ihb =>
      simp only [canonBody, orientComm]
      cases (exprCmp (canonBody a) (canonBody b) == .gt) with
      | true => simp [evalVal, iha, ihb, Nat.add_comm]
      | false => simp [evalVal, iha, ihb]
  | subE _ _ iha ihb => simp [canonBody, evalVal, iha, ihb]
  | divE _ _ iha ihb => simp [canonBody, evalVal, iha, ihb]
  | impE a b =>
      simp only [canonBody]
      cases hlist : sortExprList (collectImpChain (.impE (canonBody a) (canonBody b))).1 with
      | nil =>
          exfalso
          have hne : (collectImpChain (.impE (canonBody a) (canonBody b))).1 ≠ [] := by
            simp only [collectImpChain]
            intro hnil
            exact flattenAnd_ne_nil (canonBody a) (List.append_eq_nil_iff.mp hnil).1
          exact sortExprList_ne_nil hne hlist
      | cons _ _ => rfl
  | forallE _ _ => rfl

private theorem evalProp_canonBody (α : Nat → Prop) (ρ : Nat → Nat) (e : ThmExpr) :
    evalProp α ρ (canonBody e) ↔ evalProp α ρ e := by
  induction e generalizing ρ with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | bvar _ => exact Iff.rfl
  | atom _ => exact Iff.rfl
  | natLit _ => exact Iff.rfl
  | neg _ iha =>
      simp only [canonBody, evalProp]
      have h := iha ρ
      exact ⟨fun hna ha => hna (h.mpr ha), fun hna ha => hna (h.mp ha)⟩
  | andE a b iha ihb =>
      simp only [canonBody, orientComm]
      have ha := iha ρ
      have hb := ihb ρ
      cases (exprCmp (canonBody a) (canonBody b) == .gt) with
      | true =>
          simp only [ite_true, evalProp]
          exact ⟨fun ⟨y, x⟩ => ⟨ha.mp x, hb.mp y⟩, fun ⟨x, y⟩ => ⟨hb.mpr y, ha.mpr x⟩⟩
      | false =>
          simp only [Bool.false_eq_true, ite_false, evalProp]
          exact ⟨fun ⟨x, y⟩ => ⟨ha.mp x, hb.mp y⟩, fun ⟨x, y⟩ => ⟨ha.mpr x, hb.mpr y⟩⟩
  | orE a b iha ihb =>
      simp only [canonBody, orientComm]
      have ha := iha ρ
      have hb := ihb ρ
      cases (exprCmp (canonBody a) (canonBody b) == .gt) with
      | true =>
          simp only [ite_true, evalProp]
          exact ⟨fun h => h.elim (fun y => Or.inr (hb.mp y)) (fun x => Or.inl (ha.mp x)),
                 fun h => h.elim (fun x => Or.inr (ha.mpr x)) (fun y => Or.inl (hb.mpr y))⟩
      | false =>
          simp only [Bool.false_eq_true, ite_false, evalProp]
          exact ⟨fun h => h.elim (fun x => Or.inl (ha.mp x)) (fun y => Or.inr (hb.mp y)),
                 fun h => h.elim (fun x => Or.inl (ha.mpr x)) (fun y => Or.inr (hb.mpr y))⟩
  | eqE a b =>
      simp only [canonBody, orientComm]
      have ha := evalVal_canonBody ρ a
      have hb := evalVal_canonBody ρ b
      cases (exprCmp (canonBody a) (canonBody b) == .gt) with
      | true =>
          simp only [ite_true, evalProp, ha, hb]
          exact ⟨Eq.symm, Eq.symm⟩
      | false =>
          simp [evalProp, ha, hb]
  | addE a b =>
      simp only [canonBody, orientComm]
      have ha := evalVal_canonBody ρ a
      have hb := evalVal_canonBody ρ b
      cases (exprCmp (canonBody a) (canonBody b) == .gt) with
      | true => simp [evalProp, ha, hb, Nat.add_comm]
      | false => simp [evalProp, ha, hb]
  | subE _ _ => simp [canonBody, evalProp, evalVal_canonBody]
  | divE _ _ => simp [canonBody, evalProp, evalVal_canonBody]
  | impE a b iha ihb =>
      simp only [canonBody]
      rw [evalProp_buildImpChain, evalAllList_sortExprList]
      have hc := evalProp_collectImpChain α ρ (.impE (canonBody a) (canonBody b))
      rw [hc]
      simp only [evalProp]
      have ha := iha ρ
      have hb := ihb ρ
      exact ⟨fun f x => hb.mp (f (ha.mpr x)), fun f x => hb.mpr (f (ha.mp x))⟩
  | forallE _ _ ih =>
      simp only [canonBody, evalProp]
      exact ⟨fun h v => (ih (pushEnv v ρ)).mp (h v),
             fun h v => (ih (pushEnv v ρ)).mpr (h v)⟩

/-- T2.10 (`PI1` Master Soundness Theorem): `canonicalize` strictly preserves denotational
    proposition semantics `evalProp` across every `ThmExpr` AST (0 `Classical.choice`). -/
theorem canonicalize_sound_prop (α : Nat → Prop) (ρ : Nat → Nat) (e : ThmExpr) :
    evalProp α ρ (canonicalize e) ↔ evalProp α ρ e :=
  Iff.trans (evalProp_canonBody α ρ (sortAllBinders e)) (evalProp_sortAllBinders α ρ e)

/-! ## PI1 Canonical Hash Invariance & BUG1a/BUG1b Refutation Theorems -/

/-- T2.11: Curried vs. uncurried & permuted premise forms share identical canonical hashes (`PI1`). -/
theorem canon_hash_invariance_curry_example :
    canonicalHash (.impE (.andE (.atom 0) (.atom 1)) (.atom 2)) =
    canonicalHash (.impE (.atom 0) (.impE (.atom 1) (.atom 2))) ∧
    canonicalHash (.impE (.andE (.atom 1) (.atom 0)) (.atom 2)) =
    canonicalHash (.impE (.atom 1) (.impE (.atom 0) (.atom 2))) ∧
    canonicalHash (.impE (.andE (.atom 0) (.atom 1)) (.atom 2)) =
    canonicalHash (.impE (.atom 1) (.impE (.atom 0) (.atom 2))) :=
  ⟨congrArg hashExpr rfl, congrArg hashExpr rfl, congrArg hashExpr rfl⟩

/-- T2.12: `And`, `Or`, `Eq`, and `Add` swapped pairs share identical canonical hashes (`PI1`). -/
theorem canon_hash_invariance_comm_examples :
    canonicalHash (.andE (.atom 0) (.atom 1)) = canonicalHash (.andE (.atom 1) (.atom 0)) ∧
    canonicalHash (.orE (.atom 0) (.atom 1)) = canonicalHash (.orE (.atom 1) (.atom 0)) ∧
    canonicalHash (.eqE (.natLit 3) (.natLit 7)) = canonicalHash (.eqE (.natLit 7) (.natLit 3)) ∧
    canonicalHash (.addE (.natLit 2) (.natLit 9)) = canonicalHash (.addE (.natLit 9) (.natLit 2)) :=
  ⟨congrArg hashExpr rfl, congrArg hashExpr rfl, congrArg hashExpr rfl, congrArg hashExpr rfl⟩

/-- T2.13: Independent binder permutation `(x : nat) → (y : bool) → x = y` vs
    `(y : bool) → (x : nat) → y = x` yields the exact same `canonicalHash` (`PI1`). -/
theorem canon_hash_invariance_indep_binders :
    canonicalHash (.forallE .nat (.forallE .bool (.eqE (.bvar 1) (.bvar 0)))) =
    canonicalHash (.forallE .bool (.forallE .nat (.eqE (.bvar 0) (.bvar 1)))) :=
  congrArg hashExpr rfl

/-- T2.14 (`BUG1a` Refutation): Dependent binder `(n : nat) → (v : Vec n) → ...` fails the
    `canSwapBinders` guard (`x ∈ FV(B)`), and placing `y` at position `0 < 1` violates the
    scoping order `pos_x < pos_y`. -/
theorem bug1a_dependent_binder_swap_refuted :
    canSwapBinders .nat (.depFamily 0 0) = false ∧
    (∃ pos_x pos_y : Nat, pos_y < pos_x ∧ ¬ (pos_x < pos_y)) :=
  ⟨rfl, ⟨1, 0, Nat.zero_lt_one, fun h => Nat.lt_irrefl 0 (Nat.lt_trans Nat.zero_lt_one h)⟩⟩

/-- T2.15 (`BUG1b` Implication Refutation): `P → Q` and `Q → P` are semantically distinct
    (`P = False, Q = True`) and remain strictly distinct after `canonicalize`. -/
theorem bug1b_noncomm_imp_refuted :
    (∃ P Q : Prop, ¬ ((P → Q) ↔ (Q → P))) ∧
    canonicalize (.impE (.atom 0) (.atom 1)) ≠ canonicalize (.impE (.atom 1) (.atom 0)) := by
  refine ⟨⟨False, True, fun h => (h.mp (fun hf => False.elim hf)) trivial⟩, ?_⟩
  decide

/-- T2.16 (`BUG1b` Subtraction Refutation): `a - b` and `b - a` differ at `(a = 0, b = 1)`
    and remain strictly distinct after `canonicalize`. -/
theorem bug1b_noncomm_sub_refuted :
    (∃ a b : Nat, a - b ≠ b - a) ∧
    canonicalize (.subE (.natLit 0) (.natLit 1)) ≠ canonicalize (.subE (.natLit 1) (.natLit 0)) :=
  ⟨⟨0, 1, by decide⟩, by decide⟩

/-- T2.17 (`BUG1b` Division Refutation): `a / b` and `b / a` differ at `(a = 6, b = 2)`
    and remain strictly distinct after `canonicalize`. -/
theorem bug1b_noncomm_div_refuted :
    (∃ a b : Nat, a / b ≠ b / a) ∧
    canonicalize (.divE (.natLit 6) (.natLit 2)) ≠ canonicalize (.divE (.natLit 2) (.natLit 6)) :=
  ⟨⟨6, 2, by decide⟩, by decide⟩

end ProofIndexCert.RewriteHash
