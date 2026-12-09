import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Petit--D'Agostini, MPLA 30(9), 1550051 (2015), author-hosted 13-page
copy, PDF p.3 / printed 1550051-3, equation (11).
SHA256 e6b6ba9d9347fc704a34e652a32377725e15a919d8430bc8013fe6a38c5ad7bb.
Here Log = real natural log, ch = cosh, th = tanh, and rho is real.
Only the scalar radial coefficient is studied. Its extension is defined
separately from the printed quotient, which is undefined at zero in the source.
No pullback, metric determinant, four-dimensional extension or field equation
is assumed or certified. No hypotheses from another research programme.

The independent mathematical support uses integral factors for tanh and log cosh.
This file instead constructs the same scalar extension using the analytic
divided difference of exp. In particular, finite limits are not used as a
substitute for smoothness. The two constructions are compared in
reports/research/schwarzschild-hilbert/20261126-radial-smooth-b0675e5/
consolidation/REPONSE-APPUI.md; that comparison is not a final review.
-/

namespace SchwarzschildHilbert

open Filter
open scoped Topology

/-- A regular expression for the quotient tanh(rho)^2 / log(cosh(rho)). -/
noncomputable def radialQuotientExtension (rho : ℝ) : ℝ :=
  2 * dslope Real.exp 0 (-2 * Real.log (Real.cosh rho))

/-- The coefficient of d rho^2 in (11), with its removable value filled in. -/
noncomputable def radialCoefficientExtension (R rho : ℝ) : ℝ :=
  R ^ 2 * (1 + Real.log (Real.cosh rho)) * radialQuotientExtension rho

/-- Analytic division at zero and ordinary division elsewhere give smoothness. -/
theorem contDiff_exp_dslope_zero : ContDiff ℝ ⊤ (dslope Real.exp 0) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hp : HasFPowerSeriesAt Real.exp (NormedSpace.expSeries ℝ ℝ) 0 := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.hasFPowerSeriesAt_exp_zero_of_radius_pos
        (NormedSpace.expSeries_radius_pos ℝ ℝ)
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · have hc : ContDiffAt ℝ ⊤ (fun y : ℝ => y⁻¹ * (Real.exp y - 1)) x :=
      (contDiffAt_id.inv hx).mul (Real.contDiff_exp.contDiffAt.sub contDiffAt_const)
    apply hc.congr_of_eventuallyEq
    filter_upwards [dslope_eventuallyEq_slope_of_ne Real.exp hx] with y hy
    simpa [slope, smul_eq_mul] using hy

theorem radialQuotientExtension_zero : radialQuotientExtension 0 = 2 := by
  simp [radialQuotientExtension, dslope_same, Real.deriv_exp]

theorem contDiff_radialQuotientExtension : ContDiff ℝ ⊤ radialQuotientExtension := by
  have hL : ContDiff ℝ ⊤ (fun x : ℝ => Real.log (Real.cosh x)) :=
    Real.contDiff_cosh.log (fun x => ne_of_gt (Real.cosh_pos x))
  exact contDiff_const.mul (contDiff_exp_dslope_zero.comp (contDiff_const.mul hL))

/-- Equality to the printed quotient is asserted only on its genuine domain. -/
theorem radialQuotientExtension_eq (rho : ℝ) (hrho : rho ≠ 0) :
    radialQuotientExtension rho = Real.tanh rho ^ 2 / Real.log (Real.cosh rho) := by
  have hc : Real.cosh rho ≠ 0 := ne_of_gt (Real.cosh_pos rho)
  have hL : Real.log (Real.cosh rho) ≠ 0 :=
    ne_of_gt (Real.log_pos (Real.one_lt_cosh.mpr hrho))
  have he : Real.exp (-2 * Real.log (Real.cosh rho)) = (Real.cosh rho ^ 2)⁻¹ := by
    rw [show -2 * Real.log (Real.cosh rho) =
      -(Real.log (Real.cosh rho) + Real.log (Real.cosh rho)) by ring]
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (Real.cosh_pos rho)]
    ring
  rw [radialQuotientExtension, dslope_of_ne Real.exp (mul_ne_zero (by norm_num) hL)]
  simp only [slope, sub_zero, Real.exp_zero, smul_eq_mul, he, Real.tanh_eq_sinh_div_cosh]
  field_simp [hc, hL]
  rw [Real.sinh_sq]
  ring

theorem radialCoefficientExtension_zero (R : ℝ) :
    radialCoefficientExtension R 0 = 2 * R ^ 2 := by
  simp [radialCoefficientExtension, radialQuotientExtension_zero, mul_comm]

theorem radialCoefficientExtension_eq (R rho : ℝ) (hrho : rho ≠ 0) :
    radialCoefficientExtension R rho =
      R ^ 2 * ((1 + Real.log (Real.cosh rho)) / Real.log (Real.cosh rho)) *
        Real.tanh rho ^ 2 := by
  rw [radialCoefficientExtension, radialQuotientExtension_eq rho hrho]
  ring

theorem contDiff_radialCoefficientExtension (R : ℝ) :
    ContDiff ℝ ⊤ (radialCoefficientExtension R) := by
  exact (contDiff_const.mul (contDiff_const.add
    (Real.contDiff_cosh.log (fun x => ne_of_gt (Real.cosh_pos x))))).mul
      contDiff_radialQuotientExtension

/-- Positivity on some actual neighbourhood, with a positive scale as in the source scope. -/
theorem radialCoefficientExtension_eventually_pos (R : ℝ) (hR : 0 < R) :
    ∀ᶠ rho in 𝓝 (0 : ℝ), 0 < radialCoefficientExtension R rho := by
  have h0 : 0 < radialCoefficientExtension R 0 := by
    rw [radialCoefficientExtension_zero]
    positivity
  exact (contDiff_radialCoefficientExtension R).continuous.continuousAt.tendsto.eventually
    (isOpen_Ioi.mem_nhds h0)

end SchwarzschildHilbert
