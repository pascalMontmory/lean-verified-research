import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Exact rational arithmetic for the proposed centered lift to a versatile
Boolean function. This file checks the prescribed fiber counts and the
sign/covariance factors only. It does not construct an interpolation set,
prove matroid feasibility, or apply the correlation theorem.
-/

namespace CenteredVersatileLift

/-- The two prescribed zero-counts sum to exactly half the lifted cube. -/
theorem balanced_zero_count (N K : ℝ) :
    (N - K) * (N + K) + K * K = N * N := by
  ring

/-- On a low-threshold input, the prescribed fiber has phase mean `K/N`. -/
theorem low_fiber_phase_mean {N K : ℝ} (hN : N ≠ 0) :
    (N + K) / N - 1 = K / N := by
  field_simp [hN]

/-- On a high-threshold input, the prescribed fiber has phase mean `K/N - 1`. -/
theorem high_fiber_phase_mean :
    ∀ (N K : ℝ), K / N - 1 = -(1 - K / N) := by
  intro N K
  ring

/-- The two target conditional means equal the centered threshold sign. -/
theorem centered_sign_low (p : ℝ) :
    ((1 : ℝ) - (1 - 2 * p)) / 2 = p := by
  ring

theorem centered_sign_high (p : ℝ) :
    ((-1 : ℝ) - (1 - 2 * p)) / 2 = -(1 - p) := by
  ring

/-- Sign covariance is four times bit covariance; the lift introduces 1/2. -/
theorem centered_sign_covariance_factor (meanT meanQ productMean : ℝ) :
    (productMean - meanT * meanQ) / 2 =
      2 * (((1 - meanT - meanQ + productMean) / 4) -
        ((1 - meanT) / 2) * ((1 - meanQ) / 2)) := by
  ring

end CenteredVersatileLift

#print axioms CenteredVersatileLift.balanced_zero_count
#print axioms CenteredVersatileLift.low_fiber_phase_mean
#print axioms CenteredVersatileLift.high_fiber_phase_mean
#print axioms CenteredVersatileLift.centered_sign_low
#print axioms CenteredVersatileLift.centered_sign_high
#print axioms CenteredVersatileLift.centered_sign_covariance_factor
