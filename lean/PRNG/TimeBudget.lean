import PRNG.FiniteProbability

/-! TACM 2.0 T14: exact finite error-budget summation. The pointwise
probability bounds remain explicit inputs; Hoeffding is not derived here. -/
open scoped BigOperators
namespace PRNG.TimeBudget
open FiniteLaw FiniteProbability

theorem telescoping_budget (n : ℕ) :
    (∑ k ∈ Finset.range n, 1/(((k:ℝ)+1)*(k+2))) = 1-1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

theorem finite_budget_bound (n : ℕ) (αlevel : ℝ) (hα : 0 ≤ αlevel) :
    (∑ k ∈ Finset.range n, αlevel/(((k:ℝ)+1)*(k+2))) ≤ αlevel := by
  have he : (∑ k ∈ Finset.range n, αlevel/(((k:ℝ)+1)*(k+2))) =
      αlevel*(1-1/((n:ℝ)+1)) := by
    rw [← telescoping_budget, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  have hp : (0:ℝ) ≤ 1/((n:ℝ)+1) := by positivity
  nlinarith [mul_nonneg hα hp]

end PRNG.TimeBudget
