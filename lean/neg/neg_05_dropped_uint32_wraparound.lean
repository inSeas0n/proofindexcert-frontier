import ProofIndexCert

/-! Negative Control 05 (`BUG2b`): Claiming `UInt32` addition satisfies `x ≤ addU32 x y`
    unconditionally (dropping `x + y < 2^32`) MUST fail kernel elaboration (`rc = 1`). -/

theorem neg_05_dropped_uint32_wraparound :
    1 ≤ ProofIndexCert.SmtRewriteLower.addU32 1 4294967295 := by
  decide
