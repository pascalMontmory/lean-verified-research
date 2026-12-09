import PRNG.FiniteLaw
import Mathlib.Tactic.FieldSimp

/-!
TACM 2.0 T8: finite covariance bound with explicit assumptions. The hypotheses
must be established for the actual process; an empirical spectral gap does
not establish them. No eigenvalue/operator-norm identification is assumed.
-/
open scoped BigOperators
namespace PRNG.VarianceBounds

theorem geometric_identity (r : ℝ) (k : ℕ) :
    (1-r) * (∑ h ∈ Finset.range k, r^(h+1)) = r - r^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ r (k+1)]
    ring

theorem geometric_bound (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    (∑ h ∈ Finset.range k, r^(h+1)) ≤ r/(1-r) := by
  apply (le_div_iff (sub_pos.mpr hr1)).mpr
  have hi := geometric_identity r k
  have hp := pow_nonneg hr (k+1)
  nlinarith

theorem weighted_geometric_bound (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (k : ℕ) (w : ℕ → ℝ) (hw : ∀ h ∈ Finset.range k, w h ≤ 1) :
    (∑ h ∈ Finset.range k, w h * r^(h+1)) ≤ r/(1-r) := by
  calc
    _ ≤ ∑ h ∈ Finset.range k, r^(h+1) := by
      apply Finset.sum_le_sum
      intro h hh
      exact mul_le_of_le_one_left (pow_nonneg hr _) (hw h hh)
    _ ≤ _ := geometric_bound r hr hr1 k

theorem covariance_variance_bound (N v r V : ℝ) (hN : 0 < N) (hv : 0 ≤ v)
    (hr : 0 ≤ r) (hr1 : r < 1) (k : ℕ) (w c : ℕ → ℝ)
    (hw0 : ∀ h ∈ Finset.range k, 0 ≤ w h)
    (hw1 : ∀ h ∈ Finset.range k, w h ≤ 1)
    (hc : ∀ h ∈ Finset.range k, c h ≤ v * r^(h+1))
    (hV : V = (v + 2 * ∑ h ∈ Finset.range k, w h * c h) / N) :
    V ≤ (v/N) * ((1+r)/(1-r)) := by
  have hs : (∑ h ∈ Finset.range k, w h * c h) ≤ v * (r/(1-r)) := by
    calc
      _ ≤ ∑ h ∈ Finset.range k, v * (w h * r^(h+1)) := by
        apply Finset.sum_le_sum
        intro h hh
        nlinarith [mul_le_mul_of_nonneg_left (hc h hh) (hw0 h hh)]
      _ = v * ∑ h ∈ Finset.range k, w h * r^(h+1) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_geometric_bound r hr hr1 k w hw1) hv
  rw [hV]
  have hd : 1-r ≠ 0 := ne_of_gt (sub_pos.mpr hr1)
  have he : (v/N)*((1+r)/(1-r)) = (v+2*v*(r/(1-r)))/N := by field_simp; ring
  rw [he]
  exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hN)

theorem gap_rewrite (v N γ : ℝ) :
    (v/N)*((1+(1-γ))/(1-(1-γ))) = (v/N)*((2-γ)/γ) := by ring

end PRNG.VarianceBounds
