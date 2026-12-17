import ProofIndexCert

/-! Negative Control 07 (`BUG3a`): Claiming vacuous `False → (P ∧ Q)` is canonically
    aligned with `P ∧ Q` MUST fail Lean 4.37.0 kernel elaboration (`rc = 1`). -/

theorem neg_07_vacuous_spec_weakening :
    ProofIndexCert.RewriteHash.canonicalize (.impE .bot (.andE (.atom 0) (.atom 1))) =
    ProofIndexCert.RewriteHash.canonicalize (.andE (.atom 0) (.atom 1)) := by
  decide
