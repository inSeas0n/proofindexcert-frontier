import ProofIndexCert.ThmExprIR
import ProofIndexCert.RewriteHash

/-!
# ProofIndexCert.RepoDAGAlignment — Law PI3: FormalWeaver Frozen-Upstream DAG & Spec-Hash Alignment

Formalizes `ProofIndexCert` Law `PI3` (`arXiv:2611.40218`):
- Typed formal repository dependency graph (`DeclStatus`, `DeclNode`, `DepEdge`)
- Strict topological rank ordering `strictTopoOrder` proving general acyclicity (no self-loops,
  no 2-cycles, no arbitrary-length directed cycles)
- Frozen-upstream Merkle-DAG preservation (`upstreamsFrozenAndMatched`, `merkleNodeHash`)
- Separation of compilation (`compiledOk ∧ sorryCount = 0`) from semantic alignment
  (`dstHash = canonicalHash srcExpr`)
- Kernel-checked refutations of `BUG3a` (spec-weakening cheat `False → (P ∧ Q)` and
  conjunction-dropping `P ∧ Q ↦ P`) and `BUG3b` (unfrozen upstream hash drift `101 → 202`).

Strictly Pure-`Init` Lean 4.37.0 (zero Mathlib, zero `Classical.choice`).
-/

namespace ProofIndexCert.RepoDAGAlignment

open ProofIndexCert.IR
open ProofIndexCert.RewriteHash

/-- Lifecycle status of a formal declaration in a repository translation DAG. -/
inductive DeclStatus : Type where
  | pending : DeclStatus
  | frozen : DeclStatus
  deriving DecidableEq, Repr

/-- Upstream dependency pinning a target declaration ID and its frozen interface hash. -/
structure DepPin : Type where
  upstreamId : Nat
  pinnedHash : UInt64
  deriving DecidableEq, Repr

/-- A declaration node in a `FormalWeaver`-style formal repository DAG. -/
structure DeclNode : Type where
  id : Nat
  status : DeclStatus
  deps : List DepPin
  srcHash : UInt64
  dstHash : UInt64
  compiledOk : Bool
  sorryCount : Nat
  deriving DecidableEq, Repr

/-- Strict topological rank ordering on directed edges `(u, v)`. -/
def strictTopoOrder (rank : Nat → Nat) (edges : List (Nat × Nat)) : Prop :=
  ∀ e, e ∈ edges → rank e.1 < rank e.2

/-- Non-empty directed path relation over `edges`. -/
inductive DirPath (edges : List (Nat × Nat)) : Nat → Nat → Prop where
  | single {u v : Nat} : (u, v) ∈ edges → DirPath edges u v
  | step {u v w : Nat} : (u, v) ∈ edges → DirPath edges v w → DirPath edges u w

/-- Every upstream dependency of `v` exists, is `frozen`, and matches its pinned hash. -/
def upstreamsFrozenAndMatched (lookup : Nat → Option DeclNode) (v : DeclNode) : Prop :=
  ∀ pin, pin ∈ v.deps →
    ∃ u, lookup pin.upstreamId = some u ∧
         u.status = .frozen ∧
         u.dstHash = pin.pinnedHash

/-- A translated declaration is compiled cleanly (`0` errors, `0` sorries). -/
def compiledClean (v : DeclNode) : Prop :=
  v.compiledOk = true ∧ v.sorryCount = 0

/-- A translated declaration is semantically aligned (`PI3`): compiled cleanly AND its
    canonical `PI1` target spec hash matches its canonical source spec hash. -/
def semanticallyAligned (v : DeclNode) : Prop :=
  compiledClean v ∧ v.dstHash = v.srcHash

/-- Deterministic Merkle hash of a `DeclNode`'s frozen upstream dependency list
    (bit-exact with C++20/AVX-512 `pic_verify_repo_dag_avx512`). -/
def foldDepsHash (acc : UInt64) : List DepPin → UInt64
  | [] => acc
  | p :: rest =>
      let acc' := mix2 0x201 acc (mix2 0x202 (UInt64.ofNat p.upstreamId) p.pinnedHash)
      foldDepsHash acc' rest

/-- Deterministic Merkle commitment of a declaration node `(id, srcHash, dstHash, deps)`. -/
def merkleNodeHash (v : DeclNode) : UInt64 :=
  let base := mix2 0x200 (UInt64.ofNat v.id) (mix2 0x203 v.srcHash v.dstHash)
  foldDepsHash base v.deps

/-- Executable boolean alignment checker matching Python and C++20/AVX-512. -/
def checkNodeAlignedBool (v : DeclNode) : Bool :=
  v.compiledOk && decide (v.sorryCount = 0) && decide (v.dstHash = v.srcHash)

/-! ## Core PI3 Theorems (Strictly Constructive, 0 `Classical.choice`) -/

/-- T4.1: Strict topological ranking forbids any self-loop `(u, u)`. -/
theorem strictTopoOrder_no_self_loop {rank : Nat → Nat} {edges : List (Nat × Nat)} {u : Nat}
    (hord : strictTopoOrder rank edges) (hself : (u, u) ∈ edges) : False :=
  Nat.lt_irrefl (rank u) (hord (u, u) hself)

/-- T4.2: Strict topological ranking forbids any 2-cycle `(u, v), (v, u)`. -/
theorem strictTopoOrder_no_two_cycle {rank : Nat → Nat} {edges : List (Nat × Nat)} {u v : Nat}
    (hord : strictTopoOrder rank edges) (huv : (u, v) ∈ edges) (hvu : (v, u) ∈ edges) : False :=
  Nat.lt_irrefl (rank u) (Nat.lt_trans (hord (u, v) huv) (hord (v, u) hvu))

/-- T4.3: Strict topological rank increases strictly along every non-empty directed path. -/
theorem strictTopoOrder_path_monotone {rank : Nat → Nat} {edges : List (Nat × Nat)} {u v : Nat}
    (hord : strictTopoOrder rank edges) (hpath : DirPath edges u v) :
    rank u < rank v := by
  induction hpath with
  | single h => exact hord _ h
  | step h _ ih => exact Nat.lt_trans (hord _ h) ih

/-- T4.4 (`PI3` General Acyclicity): No non-empty directed cycle can exist in a strictly ranked DAG. -/
theorem strictTopoOrder_acyclic {rank : Nat → Nat} {edges : List (Nat × Nat)} {u : Nat}
    (hord : strictTopoOrder rank edges) (hcycle : DirPath edges u u) : False :=
  Nat.lt_irrefl (rank u) (strictTopoOrder_path_monotone hord hcycle)

/-- T4.5 (`PI3` Frozen-Upstream Preservation): If two repository snapshots agree on all
    frozen upstream declarations of `v`, admissibility (`upstreamsFrozenAndMatched`) is preserved. -/
theorem frozen_upstream_preservation {l1 l2 : Nat → Option DeclNode} {v : DeclNode}
    (hadm : upstreamsFrozenAndMatched l1 v)
    (hagree : ∀ pin, pin ∈ v.deps → l2 pin.upstreamId = l1 pin.upstreamId) :
    upstreamsFrozenAndMatched l2 v := by
  intro pin hmem
  rcases hadm pin hmem with ⟨u, hlu, hfrz, hhash⟩
  exact ⟨u, by rw [hagree pin hmem]; exact hlu, hfrz, hhash⟩

/-- T4.6 (`PI3` Executable Checker Soundness): `checkNodeAlignedBool v = true` holds iff
    `semanticallyAligned v`. -/
theorem checkNodeAlignedBool_iff (v : DeclNode) :
    checkNodeAlignedBool v = true ↔ semanticallyAligned v := by
  simp [checkNodeAlignedBool, semanticallyAligned, compiledClean]

/-- T4.7 (`PI3` Compilation vs. Alignment Separation): Compiling with `0` sorries does NOT
    imply semantic alignment (demonstrating why `FormalWeaver` separates compilation from alignment). -/
theorem compile_only_insufficient_for_alignment :
    ∃ v : DeclNode, compiledClean v ∧ ¬ semanticallyAligned v := by
  refine ⟨{ id := 1, status := .pending, deps := [], srcHash := 101, dstHash := 202,
            compiledOk := true, sorryCount := 0 }, ⟨rfl, rfl⟩, ?_⟩
  intro ⟨_, heq⟩
  exact absurd heq (by decide)

/-- T4.8 (`BUG3a` Spec-Weakening Refutation): Vacuous repair `False → (P ∧ Q)` diverges from
    `P ∧ Q` at `P = False, Q = False`, and its `PI1` canonical form strictly disagrees. -/
theorem bug3a_spec_weakening_false_imp_refuted :
    (∃ P Q : Prop, ¬ ((False → (P ∧ Q)) ↔ (P ∧ Q))) ∧
    canonicalize (.impE .bot (.andE (.atom 0) (.atom 1))) ≠
    canonicalize (.andE (.atom 0) (.atom 1)) := by
  refine ⟨⟨False, False, fun h => (h.mp (fun hf => False.elim hf)).1⟩, ?_⟩
  decide

/-- T4.9 (`BUG3a` Conjunction-Drop Refutation): Weakening `P ∧ Q` to `P` diverges at
    `P = True, Q = False`, and its `PI1` canonical form strictly disagrees. -/
theorem bug3a_conjunction_drop_refuted :
    (∃ P Q : Prop, ¬ (P ↔ (P ∧ Q))) ∧
    canonicalize (.atom 0) ≠ canonicalize (.andE (.atom 0) (.atom 1)) := by
  refine ⟨⟨True, False, fun h => (h.mp trivial).2⟩, ?_⟩
  decide

/-- T4.10 (`BUG3b` Upstream Hash Drift Refutation): Mutating frozen upstream hash `101 ↦ 202`
    refutes `upstreamsFrozenAndMatched`. -/
theorem bug3b_upstream_hash_drift_refuted :
    let uMutated : DeclNode :=
      { id := 1, status := .frozen, deps := [], srcHash := 101, dstHash := 202,
        compiledOk := true, sorryCount := 0 }
    let vChild : DeclNode :=
      { id := 2, status := .pending, deps := [{ upstreamId := 1, pinnedHash := 101 }],
        srcHash := 303, dstHash := 303, compiledOk := true, sorryCount := 0 }
    let lookup : Nat → Option DeclNode := fun i => if i = 1 then some uMutated else none
    ¬ upstreamsFrozenAndMatched lookup vChild := by
  intro uMutated vChild lookup hadm
  have hmem : ({ upstreamId := 1, pinnedHash := 101 } : DepPin) ∈ vChild.deps :=
    List.Mem.head _
  rcases hadm _ hmem with ⟨u, hlu, _, hhash⟩
  simp only [lookup, ite_true, Option.some.injEq] at hlu
  subst hlu
  exact absurd hhash (by decide)

end ProofIndexCert.RepoDAGAlignment
