import JanusAudit.KineticNormalization
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Completion of the velocity normalization calculation for src-2025-kinetic,
ASS 370:121 (2025), PDF/printed p.7, (88)-(89). The domain is t>0, P>0, Q>0,
at one spatial point; the measure is product Lebesgue measure in (Cr,Cp,Cq).
The Gaussian identity is imported from pinned Mathlib, never assumed as a
hypothesis. No Vlasov-Poisson or spatial mass claim. See the report for the
status of the GaussianIntegral compiler dependency and the required checks. -/

noncomputable section
open MeasureTheory

namespace JanusAudit

/-- Positive quadratic coefficients imply genuine velocity integrability. -/
theorem kinetic88_integrable (t P Q f0 : ℝ)
    (ht : 0 < t) (hP : 0 < P) (hQ : 0 < Q) :
    Integrable (kinetic88 t P Q f0) (volume.prod (volume.prod volume)) := by
  have hr := integrable_exp_neg_mul_sq ht
  have hp := integrable_exp_neg_mul_sq (mul_pos ht hP)
  have hq := integrable_exp_neg_mul_sq (mul_pos ht hQ)
  change Integrable (fun v => kinetic88 t P Q f0 v) _
  simp_rw [kinetic88_factorization]
  exact (hr.prod_mul (hp.prod_mul hq)).const_mul f0

/-- The value of the actual integral for an arbitrary real amplitude.
Positivity is needed for integrability, established separately above;
Mathlib's total Bochner integral identity itself holds for all real t,P,Q. -/
theorem kinetic88_integral (t P Q f0 : ℝ) :
    (∫ v, kinetic88 t P Q f0 v ∂(volume.prod (volume.prod volume))) =
      f0 * (Real.sqrt (Real.pi / t) *
        (Real.sqrt (Real.pi / (t * P)) * Real.sqrt (Real.pi / (t * Q)))) := by
  rw [kinetic88_integral_product, integral_gaussian, integral_gaussian, integral_gaussian]

/-- (89) gives density n when substituted in (88), without any transport premise. -/
theorem kinetic88_normalized (t P Q n : ℝ)
    (ht : 0 < t) (hP : 0 < P) (hQ : 0 < Q) :
    (∫ v, kinetic88 t P Q (kinetic89 t P Q n) v
      ∂(volume.prod (volume.prod volume))) = n := by
  rw [kinetic88_integral]
  exact kinetic89_gaussian_cancel t P Q n ht hP hQ

/-- On the integrable domain the normalization uniquely forces (89). -/
theorem kinetic88_normalization_iff (t P Q f0 n : ℝ)
    (ht : 0 < t) (hP : 0 < P) (hQ : 0 < Q) :
    (∫ v, kinetic88 t P Q f0 v ∂(volume.prod (volume.prod volume))) = n ↔
      f0 = kinetic89 t P Q n := by
  rw [kinetic88_integral]
  have hpos : 0 < Real.sqrt (Real.pi / t) *
      (Real.sqrt (Real.pi / (t * P)) * Real.sqrt (Real.pi / (t * Q))) := by
    positivity
  constructor
  · intro h
    apply mul_right_cancel₀ (ne_of_gt hpos)
    exact h.trans (kinetic89_gaussian_cancel t P Q n ht hP hQ).symm
  · intro h
    rw [h]
    exact kinetic89_gaussian_cancel t P Q n ht hP hQ

end JanusAudit
