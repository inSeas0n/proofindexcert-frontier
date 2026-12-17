import ProofIndexCert

/-! Negative Control 04 (`BUG2a`): Claiming `(a - b) + b = a` holds unconditionally
    over `Nat` (dropping `b ≤ a`) MUST fail Lean 4.37.0 kernel elaboration (`rc = 1`). -/

theorem neg_04_dropped_nat_truncation :
    ProofIndexCert.SmtRewriteLower.subNat 0 1 + 1 = 0 := by
  decide
