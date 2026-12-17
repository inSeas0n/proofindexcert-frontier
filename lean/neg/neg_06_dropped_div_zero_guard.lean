import ProofIndexCert

/-! Negative Control 06: Claiming `(a / b) * b = a` without `b ≠ 0` and divisibility
    guards MUST fail Lean 4.37.0 kernel elaboration (`rc = 1`). -/

theorem neg_06_dropped_div_zero_guard :
    (1 / 0) * 0 = 1 := by
  decide
