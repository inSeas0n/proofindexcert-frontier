import ProofIndexCert

/-! Negative Control 08 (`BUG3b`): Claiming downstream proof stays aligned when frozen
    upstream hash mutates `101 ↦ 202` MUST fail Lean 4.37.0 kernel elaboration (`rc = 1`). -/

theorem neg_08_unfrozen_upstream_drift :
    let uMutated : ProofIndexCert.RepoDAGAlignment.DeclNode :=
      { id := 1, status := .frozen, deps := [], srcHash := 101, dstHash := 202,
        compiledOk := true, sorryCount := 0 }
    let vChild : ProofIndexCert.RepoDAGAlignment.DeclNode :=
      { id := 2, status := .pending, deps := [{ upstreamId := 1, pinnedHash := 101 }],
        srcHash := 303, dstHash := 303, compiledOk := true, sorryCount := 0 }
    let lookup : Nat → Option ProofIndexCert.RepoDAGAlignment.DeclNode :=
      fun i => if i = 1 then some uMutated else none
    ProofIndexCert.RepoDAGAlignment.upstreamsFrozenAndMatched lookup vChild := by
  intro uMutated vChild lookup pin hmem
  cases hmem with
  | head => exact ⟨uMutated, rfl, rfl, rfl⟩
  | tail _ h => cases h
