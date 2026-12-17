import ProofIndexCert

/-! Negative Control 02 (`BUG1b`): Claiming non-commutative `P → Q` and `Q → P` share
    canonical equivalence MUST fail Lean 4.37.0 kernel elaboration (`rc = 1`). -/

theorem neg_02_noncomm_imp_merge :
    ProofIndexCert.RewriteHash.canonicalize (.impE (.atom 0) (.atom 1)) =
    ProofIndexCert.RewriteHash.canonicalize (.impE (.atom 1) (.atom 0)) := by
  decide
