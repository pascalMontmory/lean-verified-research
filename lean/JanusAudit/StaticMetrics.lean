import JanusAudit.FLRW
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
EPJC 84:1226 (2024), publisher PDF p.19 (110a-b),(111).
Common coordinate order (x^0,r,theta,phi), signature (+---).
s stands for sin(theta); substituting that value gives the printed matrix.
Both metrics use the SAME r and s. No field equations are assumed.
Q below has the orientation of (114), p.19, and (124), p.20;
the positive-sector conservation factor q, p.17 (101), is its reciprocal.
-/
namespace JanusAudit

noncomputable def staticMetric (nu lam r s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![Real.exp nu, -Real.exp lam, -(r ^ 2), -(r ^ 2) * s ^ 2]

/-- Polynomial determinant identity, including degenerate coordinate points. -/
theorem static_determinant (nu lam r s : ℝ) :
    (staticMetric nu lam r s).det = -Real.exp (nu + lam) * r ^ 4 * s ^ 2 := by
  simp [staticMetric, Matrix.det_diagonal, Fin.prod_univ_succ, Real.exp_add]
  ring

/-- Strict negativity implies nondegeneracy; r=0 and s=0 are excluded. -/
theorem static_determinant_neg (nu lam r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    (staticMetric nu lam r s).det < 0 := by
  rw [static_determinant]
  have hp : 0 < Real.exp (nu + lam) * r ^ 4 * s ^ 2 := by positivity
  nlinarith

/-- Numerator is unbarred, denominator barred. No limiting cancellation at poles. -/
theorem static_determinant_ratio (nu lam nub lamb r s : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    (staticMetric nu lam r s).det / (staticMetric nub lamb r s).det =
      Real.exp ((nu + lam) - (nub + lamb)) := by
  rw [static_determinant, static_determinant, Real.exp_sub]
  field_simp [hr, hs, Real.exp_ne_zero]
  ring

/-- Absolute determinants give the same positive quotient. -/
theorem static_abs_determinant_ratio (nu lam nub lamb r s : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    |(staticMetric nu lam r s).det| / |(staticMetric nub lamb r s).det| =
      Real.exp ((nu + lam) - (nub + lamb)) := by
  rw [abs_of_neg (static_determinant_neg nu lam r s hr hs),
    abs_of_neg (static_determinant_neg nub lamb r s hr hs), neg_div_neg_eq]
  exact static_determinant_ratio nu lam nub lamb r s hr hs

noncomputable def staticVolumeRatio (nu lam nub lamb r s : ℝ) : ℝ :=
  Real.sqrt (|(staticMetric nu lam r s).det| / |(staticMetric nub lamb r s).det|)

/-- Positive square root of the determinant ratio, not a definition by the answer. -/
theorem static_volume_ratio (nu lam nub lamb r s : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    staticVolumeRatio nu lam nub lamb r s =
      Real.exp (((nu + lam) - (nub + lamb)) / 2) := by
  unfold staticVolumeRatio
  rw [static_abs_determinant_ratio nu lam nub lamb r s hr hs]
  apply (Real.sqrt_eq_iff_sq_eq (Real.exp_pos _).le (Real.exp_pos _).le).2
  rw [sq, ← Real.exp_add, add_halves]

/-- Swapping metrics gives the reciprocal factor. -/
theorem static_volume_ratio_reciprocal (nu lam nub lamb r s : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    staticVolumeRatio nub lamb nu lam r s =
      (staticVolumeRatio nu lam nub lamb r s)⁻¹ := by
  rw [static_volume_ratio nub lamb nu lam r s hr hs,
    static_volume_ratio nu lam nub lamb r s hr hs, ← Real.exp_neg]
  congr 1
  ring

/-- Exact equality criterion at two regular radii; no spatial constancy assumed. -/
theorem static_volume_ratio_eq_iff (nu lam nub lamb : ℝ → ℝ) (r₁ r₂ s : ℝ)
    (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (hs : s ≠ 0) :
    staticVolumeRatio (nu r₁) (lam r₁) (nub r₁) (lamb r₁) r₁ s =
      staticVolumeRatio (nu r₂) (lam r₂) (nub r₂) (lamb r₂) r₂ s ↔
    (nu r₁ + lam r₁) - (nub r₁ + lamb r₁) =
      (nu r₂ + lam r₂) - (nub r₂ + lamb r₂) := by
  rw [static_volume_ratio _ _ _ _ _ _ h₁ hs, static_volume_ratio _ _ _ _ _ _ h₂ hs,
    Real.exp_eq_exp]
  constructor <;> intro h <;> linarith

/-- One functional family, not unrelated matrices at two points. L is a length. -/
noncomputable def staticWitnessNu (L r : ℝ) : ℝ := 2 * Real.log (1 + (r / L) ^ 2)

noncomputable def staticWitnessMetric (L : ℝ) (_t r s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  staticMetric (staticWitnessNu L r) 0 r s

/-- Invariance under every time translation; the reference metric is also static. -/
theorem static_witness_time_independent (L t₁ t₂ r s : ℝ) :
    staticWitnessMetric L t₁ r s = staticWitnessMetric L t₂ r s := rfl

/-- Q is computed from the determinants of the entire family. -/
theorem static_witness_ratio (L r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    staticVolumeRatio (staticWitnessNu L r) 0 0 0 r s = 1 + (r / L) ^ 2 := by
  rw [static_volume_ratio _ _ _ _ _ _ hr hs]
  simp only [staticWitnessNu, add_zero, sub_zero]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply Real.exp_log
  positivity

/-- Exact distinct values at regular radii L and 2L, on the equatorial s=1 slice. -/
theorem static_witness_values (L : ℝ) (hL : 0 < L) :
    staticVolumeRatio (staticWitnessNu L L) 0 0 0 L 1 = 2 ∧
    staticVolumeRatio (staticWitnessNu L (2 * L)) 0 0 0 (2 * L) 1 = 5 := by
  rw [static_witness_ratio _ _ _ (ne_of_gt hL) (by norm_num),
    static_witness_ratio _ _ _ (mul_ne_zero (by norm_num) (ne_of_gt hL)) (by norm_num)]
  constructor <;> field_simp <;> ring

/-- No constant describes Q on all positive radii, despite time independence. -/
theorem static_witness_not_constant (L : ℝ) (hL : 0 < L) :
    ¬ ∃ C : ℝ, ∀ r : ℝ, 0 < r →
      staticVolumeRatio (staticWitnessNu L r) 0 0 0 r 1 = C := by
  rintro ⟨C, hC⟩
  obtain ⟨h₁, h₂⟩ := static_witness_values L hL
  have hL' := hC L hL
  have h2L := hC (2 * L) (by linarith)
  linarith

end JanusAudit
