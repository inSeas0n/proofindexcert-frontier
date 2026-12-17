import ProofIndexCert

/-! Negative Control 09: Claiming a 2-node dependency cycle `[(0, 1), (1, 0)]` admits
    a strict topological rank ordering MUST fail Lean 4.37.0 kernel elaboration (`rc = 1`). -/

theorem neg_09_cyclic_repo_dag :
    ∃ rank : Nat → Nat,
      ProofIndexCert.RepoDAGAlignment.strictTopoOrder rank [(0, 1), (1, 0)] := by
  exact ⟨id, fun e _ => Nat.zero_lt_one⟩
