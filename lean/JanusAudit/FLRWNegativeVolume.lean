import JanusAudit.FLRWVolume

/-!
Source: Petit, Margnat, Zejli, EPJC 84:1226 (2024), publisher PDF p.16,
DOI 10.1140/epjc/s10052-024-13569-w, equations (91), (92a-b), (95).
PDF SHA256: 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.

Here a is the unbarred scale, b the barred scale, s = sin(theta).
This is only the scalar factor sqrt(abs(g)/abs(gbar)) in (91).
The matrices use common coordinates and common curvature k, a restriction
of (92a-b) satisfied by (95). Their time-time entries are both one.
The printed determinant (93) is not a premise and its discrepancy is retained.

Contract A allows a = 0 as algebra only. Two nondegenerate metrics require
also a != 0; signature +--- requires additionally 1-k*u^2 > 0.
Removing the absolute value uses positive scales, not just nonzero scales.
No tensor identity, kappa or coupling sign, material closure, conservation
(94), clock calibration, variable lapse or observational claim is established.
This declaration bundles three existing M2 applications; it is not a new
generalization. Applicability reviews and coordinator admission remain pending.
-/

namespace JanusAudit

/-- Negative-sector orientation of M2, with separate algebraic/positive domains. -/
theorem flrw_field_negative_volume_factor (a b u k s : ℝ)
    (hb : b ≠ 0) (hu : u ≠ 0) (hs : s ≠ 0) (hchart : 1 - k * u ^ 2 ≠ 0) :
    let qMinus := Real.sqrt (|(flrwMetric a u k s).det| / |(flrwMetric b u k s).det|)
    qMinus = |a / b| ^ 3 ∧
      (a ≠ 0 → 0 < qMinus) ∧
      (0 < a → 0 < b → qMinus = (a / b) ^ 3) := by
  change flrwVolumeFactor b a u k s = |a / b| ^ 3 ∧
    (a ≠ 0 → 0 < flrwVolumeFactor b a u k s) ∧
    (0 < a → 0 < b → flrwVolumeFactor b a u k s = (a / b) ^ 3)
  exact ⟨flrw_volume_factor_eq_abs_cube b a u k s hb hu hs hchart,
    (fun ha => flrw_volume_factor_pos b a u k s hb ha hu hs hchart),
    (fun ha hbpos => flrw_volume_factor_eq_cube b a u k s hbpos ha hu hs hchart)⟩

end JanusAudit
