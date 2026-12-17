import ProofIndexCert

/-! Negative Control 03: Claiming non-commutative `a - b` and `b - a` normalize
    identically MUST fail Lean 4.37.0 kernel elaboration (`rc = 1`). -/

theorem neg_03_noncomm_sub_merge :
    ProofIndexCert.RewriteHash.canonicalize (.subE (.natLit 0) (.natLit 1)) =
    ProofIndexCert.RewriteHash.canonicalize (.subE (.natLit 1) (.natLit 0)) := by
  decide
