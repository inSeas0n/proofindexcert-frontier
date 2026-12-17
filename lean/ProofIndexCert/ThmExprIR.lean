/-!
# ProofIndexCert.ThmExprIR — Pure-Init Theorem Expression IR, Structural Hash & Semantics

Defines the core `ProofIndexIR` representation (`SortTag`, `ThmExpr`, `NamedThmExpr`),
De Bruijn compilation (`toDeBruijn`), deterministic `UInt64` SplitMix64/Merkle hashing
(`splitMix64`, `mix2`, `hashSortTag`, `hashExpr`), denotational semantics (`evalProp`,
`evalBool`), and constructive non-vacuity inhabitation witnesses.

Strictly Pure-`Init` Lean 4.37.0 (zero Mathlib, zero `Classical.choice`).
-/

namespace ProofIndexCert.IR

/-- Sort annotations supporting both non-dependent sorts and dependent type families
    (`depFamily familyId argBVar` referencing De Bruijn index `argBVar`). -/
inductive SortTag : Type where
  | prop : SortTag
  | nat : SortTag
  | int : SortTag
  | uint32 : SortTag
  | bool : SortTag
  | depFamily : Nat → Nat → SortTag
  deriving DecidableEq, Repr

/-- Well-scoped De Bruijn theorem expression AST (`ProofIndexIR`). -/
inductive ThmExpr : Type where
  | top : ThmExpr
  | bot : ThmExpr
  | bvar : Nat → ThmExpr
  | atom : Nat → ThmExpr
  | natLit : Nat → ThmExpr
  | neg : ThmExpr → ThmExpr
  | andE : ThmExpr → ThmExpr → ThmExpr
  | orE : ThmExpr → ThmExpr → ThmExpr
  | impE : ThmExpr → ThmExpr → ThmExpr
  | eqE : ThmExpr → ThmExpr → ThmExpr
  | addE : ThmExpr → ThmExpr → ThmExpr
  | subE : ThmExpr → ThmExpr → ThmExpr
  | divE : ThmExpr → ThmExpr → ThmExpr
  | forallE : SortTag → ThmExpr → ThmExpr
  deriving DecidableEq, Repr

/-- Named front-end theorem expression AST prior to De Bruijn α-normalization. -/
inductive NamedThmExpr : Type where
  | top : NamedThmExpr
  | bot : NamedThmExpr
  | var : String → NamedThmExpr
  | atom : Nat → NamedThmExpr
  | natLit : Nat → NamedThmExpr
  | neg : NamedThmExpr → NamedThmExpr
  | andE : NamedThmExpr → NamedThmExpr → NamedThmExpr
  | orE : NamedThmExpr → NamedThmExpr → NamedThmExpr
  | impE : NamedThmExpr → NamedThmExpr → NamedThmExpr
  | eqE : NamedThmExpr → NamedThmExpr → NamedThmExpr
  | addE : NamedThmExpr → NamedThmExpr → NamedThmExpr
  | subE : NamedThmExpr → NamedThmExpr → NamedThmExpr
  | divE : NamedThmExpr → NamedThmExpr → NamedThmExpr
  | forallE : String → SortTag → NamedThmExpr → NamedThmExpr
  deriving DecidableEq, Repr

/-- Lookup a variable name's De Bruijn index in the binder context (head = index 0). -/
def lookupName : List String → String → Option Nat
  | [], _ => none
  | h :: t, name =>
      if h = name then some 0
      else (lookupName t name).map (· + 1)

/-- Compile a named theorem expression into De Bruijn `ThmExpr` (α-normalization). -/
def toDeBruijn (ctx : List String) : NamedThmExpr → Option ThmExpr
  | .top => some .top
  | .bot => some .bot
  | .var name => (lookupName ctx name).map .bvar
  | .atom id => some (.atom id)
  | .natLit n => some (.natLit n)
  | .neg a => (toDeBruijn ctx a).map .neg
  | .andE a b => do
      let a' ← toDeBruijn ctx a
      let b' ← toDeBruijn ctx b
      pure (.andE a' b')
  | .orE a b => do
      let a' ← toDeBruijn ctx a
      let b' ← toDeBruijn ctx b
      pure (.orE a' b')
  | .impE a b => do
      let a' ← toDeBruijn ctx a
      let b' ← toDeBruijn ctx b
      pure (.impE a' b')
  | .eqE a b => do
      let a' ← toDeBruijn ctx a
      let b' ← toDeBruijn ctx b
      pure (.eqE a' b')
  | .addE a b => do
      let a' ← toDeBruijn ctx a
      let b' ← toDeBruijn ctx b
      pure (.addE a' b')
  | .subE a b => do
      let a' ← toDeBruijn ctx a
      let b' ← toDeBruijn ctx b
      pure (.subE a' b')
  | .divE a b => do
      let a' ← toDeBruijn ctx a
      let b' ← toDeBruijn ctx b
      pure (.divE a' b')
  | .forallE name ty body => do
      let body' ← toDeBruijn (name :: ctx) body
      pure (.forallE ty body')

/-- Pure `UInt64` SplitMix64 finalizer (bit-exact across Lean 4.37.0, Python, and C++20/AVX-512). -/
def splitMix64 (x : UInt64) : UInt64 :=
  let z1 := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  z2 ^^^ (z2 >>> 31)

/-- Unified 2-input domain-separated SplitMix64/Merkle mixer. -/
def mix2 (tag a b : UInt64) : UInt64 :=
  let h0 := splitMix64 (tag + 0x9e3779b97f4a7c15)
  let h1 := splitMix64 (h0 ^^^ (a + 0x9e3779b97f4a7c15))
  splitMix64 (h1 ^^^ (b + 0x517cc1b727220a95))

/-- Unary constant pad for single-child nodes (`neg`). -/
def unaryPad : UInt64 := 0x6a09e667f3bcc908

/-- Deterministic structural hash of a `SortTag`. -/
def hashSortTag : SortTag → UInt64
  | .prop => mix2 0x100 0 0
  | .nat => mix2 0x101 0 0
  | .int => mix2 0x102 0 0
  | .uint32 => mix2 0x103 0 0
  | .bool => mix2 0x104 0 0
  | .depFamily fid arg => mix2 0x105 (UInt64.ofNat fid) (UInt64.ofNat arg)

/-- Deterministic bottom-up Merkle structural hash of a De Bruijn `ThmExpr`. -/
def hashExpr : ThmExpr → UInt64
  | .top => mix2 0x00 0 0
  | .bot => mix2 0x01 0 0
  | .bvar i => mix2 0x02 (UInt64.ofNat i) 0
  | .atom id => mix2 0x03 (UInt64.ofNat id) 0
  | .natLit n => mix2 0x04 (UInt64.ofNat n) 0
  | .neg a => mix2 0x05 (hashExpr a) unaryPad
  | .andE a b => mix2 0x06 (hashExpr a) (hashExpr b)
  | .orE a b => mix2 0x07 (hashExpr a) (hashExpr b)
  | .impE a b => mix2 0x08 (hashExpr a) (hashExpr b)
  | .eqE a b => mix2 0x09 (hashExpr a) (hashExpr b)
  | .addE a b => mix2 0x0A (hashExpr a) (hashExpr b)
  | .subE a b => mix2 0x0B (hashExpr a) (hashExpr b)
  | .divE a b => mix2 0x0C (hashExpr a) (hashExpr b)
  | .forallE ty body => mix2 0x0D (hashSortTag ty) (hashExpr body)

/-- Check whether De Bruijn index `k` occurs free in `SortTag`. -/
def tyHasFreeVar (t : SortTag) (k : Nat) : Bool :=
  match t with
  | .prop => false
  | .nat => false
  | .int => false
  | .uint32 => false
  | .bool => false
  | .depFamily _ arg => decide (arg = k)

/-- Check whether every free De Bruijn index in `t` is strictly less than `depth`. -/
def tyScoped (depth : Nat) (t : SortTag) : Bool :=
  match t with
  | .prop => true
  | .nat => true
  | .int => true
  | .uint32 => true
  | .bool => true
  | .depFamily _ arg => decide (arg < depth)

/-- Check whether every free De Bruijn index in `e` is strictly less than `depth`. -/
def wellScoped (depth : Nat) : ThmExpr → Bool
  | .top => true
  | .bot => true
  | .bvar i => decide (i < depth)
  | .atom _ => true
  | .natLit _ => true
  | .neg a => wellScoped depth a
  | .andE a b => wellScoped depth a && wellScoped depth b
  | .orE a b => wellScoped depth a && wellScoped depth b
  | .impE a b => wellScoped depth a && wellScoped depth b
  | .eqE a b => wellScoped depth a && wellScoped depth b
  | .addE a b => wellScoped depth a && wellScoped depth b
  | .subE a b => wellScoped depth a && wellScoped depth b
  | .divE a b => wellScoped depth a && wellScoped depth b
  | .forallE ty body => tyScoped depth ty && wellScoped (depth + 1) body

/-- Value-level arithmetic evaluator for numeric sub-terms under De Bruijn env `ρ`. -/
def evalVal (ρ : Nat → Nat) : ThmExpr → Nat
  | .top => 0
  | .bot => 0
  | .bvar i => ρ i
  | .atom _ => 0
  | .natLit n => n
  | .neg _ => 0
  | .andE _ _ => 0
  | .orE _ _ => 0
  | .impE _ _ => 0
  | .eqE _ _ => 0
  | .addE a b => evalVal ρ a + evalVal ρ b
  | .subE a b => evalVal ρ a - evalVal ρ b
  | .divE a b => evalVal ρ a / evalVal ρ b
  | .forallE _ _ => 0

/-- Push a new bound value `v` at De Bruijn index 0, shifting existing bindings up by 1. -/
def pushEnv (v : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => v
  | n + 1 => ρ n

/-- Full denotational proposition semantics of `ThmExpr` under atom valuation `α` and
    De Bruijn environment `ρ`. -/
def evalProp (α : Nat → Prop) (ρ : Nat → Nat) : ThmExpr → Prop
  | .top => True
  | .bot => False
  | .bvar i => ρ i ≠ 0
  | .atom id => α id
  | .natLit n => n ≠ 0
  | .neg a => ¬ evalProp α ρ a
  | .andE a b => evalProp α ρ a ∧ evalProp α ρ b
  | .orE a b => evalProp α ρ a ∨ evalProp α ρ b
  | .impE a b => evalProp α ρ a → evalProp α ρ b
  | .eqE a b => evalVal ρ a = evalVal ρ b
  | .addE a b => evalVal ρ a + evalVal ρ b ≠ 0
  | .subE a b => evalVal ρ a - evalVal ρ b ≠ 0
  | .divE a b => evalVal ρ a / evalVal ρ b ≠ 0
  | .forallE _ body => ∀ v : Nat, evalProp α (pushEnv v ρ) body

/-- Executable finite boolean evaluator for deterministic 3-way parity testing. -/
def evalBool (α : Nat → Bool) (ρ : Nat → Nat) (domBound : Nat) : ThmExpr → Bool
  | .top => true
  | .bot => false
  | .bvar i => ρ i != 0
  | .atom id => α id
  | .natLit n => n != 0
  | .neg a => !(evalBool α ρ domBound a)
  | .andE a b => evalBool α ρ domBound a && evalBool α ρ domBound b
  | .orE a b => evalBool α ρ domBound a || evalBool α ρ domBound b
  | .impE a b => !(evalBool α ρ domBound a) || evalBool α ρ domBound b
  | .eqE a b => evalVal ρ a == evalVal ρ b
  | .addE a b => (evalVal ρ a + evalVal ρ b) != 0
  | .subE a b => (evalVal ρ a - evalVal ρ b) != 0
  | .divE a b => (evalVal ρ a / evalVal ρ b) != 0
  | .forallE _ body =>
      let rec checkAll : Nat → Bool
        | 0 => true
        | k + 1 => evalBool α (pushEnv k ρ) domBound body && checkAll k
      checkAll domBound

/-! ## Core IR Theorems (Strictly Constructive, 0 `Classical.choice`) -/

/-- T1.1: `hashExpr` is strictly deterministic (congruent under equality). -/
theorem hashExpr_deterministic {e1 e2 : ThmExpr} (h : e1 = e2) :
    hashExpr e1 = hashExpr e2 := by
  subst h
  rfl

/-- T1.2: `hashSortTag` is strictly deterministic. -/
theorem hashSortTag_deterministic {t1 t2 : SortTag} (h : t1 = t2) :
    hashSortTag t1 = hashSortTag t2 := by
  subst h
  rfl

/-- T1.3: α-renaming bound variables `x ↦ y` in `∀ x : nat, x = x` compiles to the
    exact same De Bruijn `ThmExpr`. -/
theorem toDeBruijn_alpha_invariance_refl (x y : String) :
    toDeBruijn [] (.forallE x .nat (.eqE (.var x) (.var x))) =
    toDeBruijn [] (.forallE y .nat (.eqE (.var y) (.var y))) := by
  simp [toDeBruijn, lookupName]

/-- T1.4: α-renaming bound variables preserves structural `hashExpr`. -/
theorem toDeBruijn_alpha_invariance_hash (x y : String) :
    (toDeBruijn [] (.forallE x .nat (.eqE (.var x) (.var x)))).map hashExpr =
    (toDeBruijn [] (.forallE y .nat (.eqE (.var y) (.var y)))).map hashExpr := by
  rw [toDeBruijn_alpha_invariance_refl x y]

/-- T1.5: Dependent type family `depFamily fid arg` has free variable `k` iff `arg = k`. -/
theorem depFamily_freeVar_iff (fid arg k : Nat) :
    tyHasFreeVar (.depFamily fid arg) k = true ↔ arg = k :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- T1.6: Non-dependent primitive sorts contain no free De Bruijn variables. -/
theorem nonDep_sort_no_freeVar (k : Nat) :
    tyHasFreeVar .prop k = false ∧
    tyHasFreeVar .nat k = false ∧
    tyHasFreeVar .int k = false ∧
    tyHasFreeVar .uint32 k = false ∧
    tyHasFreeVar .bool k = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- T1.7: Constructive inhabitation witness for `ThmExpr.top`. -/
theorem evalProp_top_inhabited (α : Nat → Prop) (ρ : Nat → Nat) :
    evalProp α ρ .top :=
  trivial

/-- T1.8: Constructive inhabitation witness for syntactic reflexivity `eqE e e`. -/
theorem evalProp_refl_inhabited (α : Nat → Prop) (ρ : Nat → Nat) (e : ThmExpr) :
    evalProp α ρ (.eqE e e) :=
  rfl

/-- Helper: `evalVal` depends only on bound variables `< depth` for well-scoped terms. -/
theorem evalVal_env_agree {e : ThmExpr} {d : Nat} {ρ1 ρ2 : Nat → Nat}
    (hws : wellScoped d e = true)
    (hagree : ∀ i, i < d → ρ1 i = ρ2 i) :
    evalVal ρ1 e = evalVal ρ2 e := by
  induction e generalizing d ρ1 ρ2 with
  | bvar i =>
      simp only [wellScoped, decide_eq_true_eq] at hws
      exact hagree i hws
  | natLit n => rfl
  | addE a b iha ihb =>
      simp only [wellScoped, Bool.and_eq_true] at hws
      simp only [evalVal]
      rw [iha hws.1 hagree, ihb hws.2 hagree]
  | subE a b iha ihb =>
      simp only [wellScoped, Bool.and_eq_true] at hws
      simp only [evalVal]
      rw [iha hws.1 hagree, ihb hws.2 hagree]
  | divE a b iha ihb =>
      simp only [wellScoped, Bool.and_eq_true] at hws
      simp only [evalVal]
      rw [iha hws.1 hagree, ihb hws.2 hagree]
  | _ => rfl

/-- T1.9: Closed (`wellScoped 0`) theorem expressions have environment-independent
    denotational semantics (`evalProp`). -/
theorem evalProp_env_agree {e : ThmExpr} {d : Nat} {α : Nat → Prop} {ρ1 ρ2 : Nat → Nat}
    (hws : wellScoped d e = true)
    (hagree : ∀ i, i < d → ρ1 i = ρ2 i) :
    evalProp α ρ1 e ↔ evalProp α ρ2 e := by
  induction e generalizing d ρ1 ρ2 with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | bvar i =>
      simp only [wellScoped, decide_eq_true_eq] at hws
      simp only [evalProp, hagree i hws]
  | atom _ => exact Iff.rfl
  | natLit _ => exact Iff.rfl
  | neg a iha =>
      simp only [wellScoped] at hws
      simp only [evalProp]
      have h := iha hws hagree
      exact ⟨fun hna ha => hna (h.mpr ha), fun hna ha => hna (h.mp ha)⟩
  | andE a b iha ihb =>
      simp only [wellScoped, Bool.and_eq_true] at hws
      simp only [evalProp]
      have ha := iha hws.1 hagree
      have hb := ihb hws.2 hagree
      exact ⟨fun ⟨x, y⟩ => ⟨ha.mp x, hb.mp y⟩, fun ⟨x, y⟩ => ⟨ha.mpr x, hb.mpr y⟩⟩
  | orE a b iha ihb =>
      simp only [wellScoped, Bool.and_eq_true] at hws
      simp only [evalProp]
      have ha := iha hws.1 hagree
      have hb := ihb hws.2 hagree
      exact ⟨fun h => h.elim (fun x => Or.inl (ha.mp x)) (fun y => Or.inr (hb.mp y)),
             fun h => h.elim (fun x => Or.inl (ha.mpr x)) (fun y => Or.inr (hb.mpr y))⟩
  | impE a b iha ihb =>
      simp only [wellScoped, Bool.and_eq_true] at hws
      simp only [evalProp]
      have ha := iha hws.1 hagree
      have hb := ihb hws.2 hagree
      exact ⟨fun f x => hb.mp (f (ha.mpr x)), fun f x => hb.mpr (f (ha.mp x))⟩
  | eqE a b =>
      simp only [wellScoped, Bool.and_eq_true] at hws
      simp only [evalProp]
      rw [evalVal_env_agree hws.1 hagree, evalVal_env_agree hws.2 hagree]
  | addE a b =>
      simp only [wellScoped, Bool.and_eq_true] at hws
      simp only [evalProp]
      rw [evalVal_env_agree hws.1 hagree, evalVal_env_agree hws.2 hagree]
  | subE a b =>
      simp only [wellScoped, Bool.and_eq_true] at hws
      simp only [evalProp]
      rw [evalVal_env_agree hws.1 hagree, evalVal_env_agree hws.2 hagree]
  | divE a b =>
      simp only [wellScoped, Bool.and_eq_true] at hws
      simp only [evalProp]
      rw [evalVal_env_agree hws.1 hagree, evalVal_env_agree hws.2 hagree]
  | forallE ty body ih =>
      simp only [wellScoped, Bool.and_eq_true] at hws
      simp only [evalProp]
      constructor
      · intro h v
        have h' : ∀ i, i < d + 1 → pushEnv v ρ1 i = pushEnv v ρ2 i := by
          intro i hi
          cases i with
          | zero => rfl
          | succ k => exact hagree k (Nat.lt_of_succ_lt_succ hi)
        exact (ih hws.2 h').mp (h v)
      · intro h v
        have h' : ∀ i, i < d + 1 → pushEnv v ρ1 i = pushEnv v ρ2 i := by
          intro i hi
          cases i with
          | zero => rfl
          | succ k => exact hagree k (Nat.lt_of_succ_lt_succ hi)
        exact (ih hws.2 h').mpr (h v)

/-- T1.10: Specialized corollary — closed expressions (`wellScoped 0 e = true`) are
    completely invariant to arbitrary changes in the De Bruijn environment. -/
theorem wellScoped_closed_eval_indep {e : ThmExpr} {α : Nat → Prop} {ρ1 ρ2 : Nat → Nat}
    (hclosed : wellScoped 0 e = true) :
    evalProp α ρ1 e ↔ evalProp α ρ2 e :=
  evalProp_env_agree hclosed (fun _ hi => absurd hi (Nat.not_lt_zero _))

end ProofIndexCert.IR
