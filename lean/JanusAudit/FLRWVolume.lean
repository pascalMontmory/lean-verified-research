import JanusAudit.FLRW
import Mathlib.Data.Real.Sqrt

/-!
EPJC 84:1226 (2024), DOI 10.1140/epjc/s10052-024-13569-w, p.16:
the scalar factor in (90), calculated from (92a-b), with common curvature
(as in (95)). Here b denotes the barred scale and s denotes sin(theta).
The factor is defined from determinants, not from the claimed cubic reduction.
The printed determinants (93) are not used; their discrepancy is preserved in
FLRW.lean. Results are pointwise real matrix algebra. D != 0 suffices for the
identities; D > 0 and nonzero scales are needed for two metrics of signature
+---. No field equation, material conservation, clock identification or
empirical validation is established. Contract A includes b = 0 algebraically.
-/

namespace JanusAudit

/-- Principal square root of the absolute determinant quotient in (90).
Common u,k,s implement the restricted pair of metrics (92a-b). -/
noncomputable def flrwVolumeFactor (a b u k s : ℝ) : ℝ :=
  Real.sqrt (|(flrwMetric b u k s).det| / |(flrwMetric a u k s).det|)

/-- Contract A: reduction on a regular denominator chart; b may vanish. -/
theorem flrw_volume_factor_eq_abs_cube (a b u k s : ℝ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hs : s ≠ 0) (hchart : 1 - k * u ^ 2 ≠ 0) :
    flrwVolumeFactor a b u k s = |b / a| ^ 3 := by
  unfold flrwVolumeFactor
  rw [← abs_div, flrw_determinant_ratio a b u k s ha hu hs hchart, abs_pow]
  have hpow : |b / a| ^ 6 = (|b / a| ^ 3) ^ 2 := by ring
  rw [hpow, Real.sqrt_sq (pow_nonneg (abs_nonneg (b / a)) 3)]

/-- Contract B: nonzero numerator scale makes the factor strictly positive. -/
theorem flrw_volume_factor_pos (a b u k s : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (hs : s ≠ 0)
    (hchart : 1 - k * u ^ 2 ≠ 0) :
    0 < flrwVolumeFactor a b u k s := by
  rw [flrw_volume_factor_eq_abs_cube a b u k s ha hu hs hchart]
  exact pow_pos (abs_pos.mpr (div_ne_zero hb ha)) 3

/-- Contract C: positive scales allow removal of the absolute value. -/
theorem flrw_volume_factor_eq_cube (a b u k s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : u ≠ 0) (hs : s ≠ 0)
    (hchart : 1 - k * u ^ 2 ≠ 0) :
    flrwVolumeFactor a b u k s = (b / a) ^ 3 := by
  rw [flrw_volume_factor_eq_abs_cube a b u k s (ne_of_gt ha) hu hs hchart,
    abs_of_pos (div_pos hb ha)]

/-- Exact sign witness: a negative scale cannot give a negative square root. -/
theorem flrw_volume_opposite_sign_witness :
    flrwVolumeFactor 1 (-1) 1 0 1 = 1 ∧
    flrwVolumeFactor 1 (-1) 1 0 1 ≠ ((-1 : ℝ) / 1) ^ 3 := by
  norm_num [flrwVolumeFactor, flrw_determinant]

/-- Exact boundary checks: zero numerator is allowed in A; u=0 is excluded.
The second value uses Lean's totalized division and is not metric geometry. -/
theorem flrw_volume_zero_witnesses :
    flrwVolumeFactor 1 0 1 0 1 = 0 ∧
    flrwVolumeFactor 1 1 0 0 1 = 0 ∧ (1 : ℝ) ^ 3 = 1 := by
  norm_num [flrwVolumeFactor, flrw_determinant]

/-- With different curvatures the absolute determinant quotient need not be 1,
even for equal positive scales and regular +--- coordinate matrices. -/
theorem flrw_volume_distinct_curvature_witness :
    |(flrwMetric 1 1 (-1) 1).det| / |(flrwMetric 1 1 0 1).det| = (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≠ ((1 : ℝ) / 1) ^ 6 := by
  norm_num [flrw_determinant]

end JanusAudit
