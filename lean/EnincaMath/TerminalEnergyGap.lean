import EnincaMath.EffectiveProfile

/-!
EM-003/G5a: the terminal difference of the existing effective energy.
Internal sources, version 1, at ce62a8fca6b3d0baa0c66b83589c73e44a5f629f:
* EM-003-global-amplitude-threshold-v1.md, G5 and G5a, lines 142-172;
* EM-003-G5-G3-premises-v1.md, section 5, lines 207-218.
Both sources are in docs/programs/enincamath/.
The witness retains a(t)=1+M*t and k=epsilon-M^2 through g5Energy.
No supremum, superthreshold specialization, arbitrary prescribed k or physics claim.
-/

namespace EnincaMath

/-- G5a before taking absolute values; the junction theorem supplies both endpoints. -/
theorem g5_energy_terminal_delta (M ε η h r lam : ℝ)
    (hr : 0 < r) (hrh : r < h) (hlam : lam ≠ 0) :
    g5Energy M ε η h r lam h - g5Energy M ε η h r lam 0 =
      (3 * M * ε * h + η * h - η * r / 2) / lam := by
  have hj := g5_profile_junctions η h r hr hrh
  unfold g5Energy
  rw [hj.2.2.2.1, hj.2.1.1]
  unfold g5Affine
  field_simp [hlam]
  ring

/-- Positivity is derived without dividing by M or epsilon, including their zero cases. -/
theorem g5_terminal_numerator_pos (M ε η h r : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η)
    (hr : 0 < r) (hrh : r < h) :
    0 < 3 * M * ε * h + η * h - η * r / 2 := by
  have hh : 0 < h := lt_trans hr hrh
  have hb : 0 ≤ 3 * M * ε * h :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hε) hh.le
  have hp : 0 < η * (h - r / 2) := mul_pos hη (by linarith)
  nlinarith

/-- G5a for either sign of nonzero lambda, with the exact positive terminal gap. -/
theorem g5_energy_terminal_abs (M ε η h r lam : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η)
    (hr : 0 < r) (hrh : r < h) (hlam : lam ≠ 0) :
    |g5Energy M ε η h r lam h - g5Energy M ε η h r lam 0| =
      (3 * M * ε * h + η * h) / |lam| - η * r / (2 * |lam|) := by
  rw [g5_energy_terminal_delta M ε η h r lam hr hrh hlam, abs_div,
    abs_of_pos (g5_terminal_numerator_pos M ε η h r hM hε hη hr hrh)]
  field_simp [ne_of_gt (abs_pos.mpr hlam)]
  ring

end EnincaMath
