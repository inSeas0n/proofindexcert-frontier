import ProofIndexCert

/-! Negative Control 10 (`BUG4`): Claiming `CertifiedVerdict` accepts `False` under
    contradictory hypotheses `x > 5 ∧ x < 3` MUST fail kernel elaboration (`rc = 1`). -/

theorem neg_10_vacuous_unsat_accept :
    ProofIndexCert.AntiVacuityGuard.CertifiedVerdict
      ProofIndexCert.AntiVacuityGuard.bug4ContradictoryHyp (fun _ => false) := by
  exact ⟨⟨4, show 5 < 4 ∧ 4 < 3 by decide⟩, ProofIndexCert.AntiVacuityGuard.bug4_unguarded_unsat_admits_false⟩
