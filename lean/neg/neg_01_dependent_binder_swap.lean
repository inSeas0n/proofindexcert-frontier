import ProofIndexCert

/-! Negative Control 01 (`BUG1a`): Claiming dependent binder `(n : Nat) -> (v : Vec n)`
    may be freely swapped MUST fail Lean 4.37.0 kernel elaboration (`rc = 1`). -/

theorem neg_01_dependent_binder_swap :
    ProofIndexCert.RewriteHash.canSwapBinders .nat (.depFamily 0 0) = true := by
  decide
