import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Prime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary foundation for OEIS A209328

`TwinPrime p` means that both `p` and `p + 2` are prime. We make no
assumption that infinitely many such pairs exist. All sums are over
natural numbers, with a zero term outside the twin-prime support.
-/

namespace Montmory

def TwinPrime (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

instance (p : ℕ) : Decidable (TwinPrime p) := inferInstanceAs (Decidable (_ ∧ _))

noncomputable def term (p : ℕ) : ℝ :=
  if TwinPrime p then 1 / ((p : ℝ) * ((p : ℝ) + 2)) else 0

noncomputable def M : ℝ := ∑' p : ℕ, term p

/-- The cutoff includes every lower prime `p ≤ N`. -/
noncomputable def partialSum (N : ℕ) : ℝ := ∑ p ∈ Finset.range (N + 1), term p

noncomputable def remainder (N : ℕ) : ℝ := M - partialSum N

theorem term_nonneg (p : ℕ) : 0 ≤ term p := by
  unfold term
  split_ifs <;> positivity

theorem reciprocal_product_identity {x : ℝ} (hx : x ≠ 0) (hx2 : x + 2 ≠ 0) :
    1 / (x * (x + 2)) = (1 / 2 : ℝ) * (1 / x - 1 / (x + 2)) := by
  field_simp

theorem term_le_pseries (p : ℕ) : term p ≤ 1 / (p : ℝ) ^ 2 := by
  unfold term
  split_ifs with hp
  · have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.1.pos
    apply one_div_le_one_div_of_le (sq_pos_of_pos hp0)
    nlinarith
  · positivity

/-- Absolute convergence follows from the convergent `p = 2` series. -/
theorem summable_term : Summable term := by
  exact Summable.of_nonneg_of_le term_nonneg term_le_pseries
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))

theorem M_nonneg : 0 ≤ M := tsum_nonneg term_nonneg

theorem partial_le_M (N : ℕ) : partialSum N ≤ M := by
  exact sum_le_tsum _ (fun p _ => term_nonneg p) summable_term

theorem remainder_nonneg (N : ℕ) : 0 ≤ remainder N := by
  exact sub_nonneg.mpr (partial_le_M N)

theorem remainder_eq_tail (N : ℕ) :
    remainder N = ∑' k : ℕ, term (k + (N + 1)) := by
  have h := sum_add_tsum_nat_add (N + 1) summable_term
  unfold remainder M partialSum
  linarith

/-- Pointwise elementary comparison used for the tail estimate. -/
theorem term_le_telescoping (p : ℕ) (hp : 0 < p) :
    term p ≤ 1 / (p : ℝ) - 1 / ((p : ℝ) + 1) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  have hp1 : 0 < (p : ℝ) + 1 := by positivity
  have hid : 1 / ((p : ℝ) * ((p : ℝ) + 1)) =
      1 / (p : ℝ) - 1 / ((p : ℝ) + 1) := by
    field_simp
  rw [← hid]
  unfold term
  split_ifs
  · apply one_div_le_one_div_of_le (mul_pos hp0 hp1)
    nlinarith
  · positivity

theorem finite_tail_bound (N m : ℕ) :
    (∑ k ∈ Finset.range m, term (k + (N + 1))) ≤
      1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h := term_le_telescoping (m + (N + 1)) (by omega)
    push_cast at h ⊢
    convert add_le_add ih h using 1
    ring

/-- A fully unconditional, explicit tail certificate. -/
theorem remainder_le (N : ℕ) : remainder N ≤ 1 / ((N : ℝ) + 1) := by
  rw [remainder_eq_tail]
  apply Real.tsum_le_of_sum_range_le (fun k => term_nonneg _)
  intro m
  exact (finite_tail_bound N m).trans (sub_le_self _ (by positivity))

/-- The geometric expansion of one summand, with its exact domain. -/
theorem kernel_hasSum {x : ℝ} (hx : 2 < x) :
    HasSum (fun k : ℕ => (-2 : ℝ) ^ k / x ^ (k + 2)) (1 / (x * (x + 2))) := by
  have hx0 : 0 < x := by linarith
  have hr : |(-2 : ℝ) / x| < 1 := by
    rw [abs_div, abs_of_pos hx0]
    norm_num
    exact (div_lt_one hx0).mpr hx
  have h := (hasSum_geometric_of_abs_lt_one hr).mul_left (1 / x ^ 2)
  have heq : (1 / x ^ 2) * (1 - (-2 : ℝ) / x)⁻¹ = 1 / (x * (x + 2)) := by
    field_simp
    ring
  rw [heq] at h
  convert h using 1
  ext k
  rw [div_pow, pow_add]
  ring

end Montmory
