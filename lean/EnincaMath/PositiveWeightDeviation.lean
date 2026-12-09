import EnincaMath.PositiveWeightControl

/-!
EM-005-M2/W1a. Internal corollary of W1, not a physical field equation.
Source: docs/programs/enincamath/EM-005-positive-weight-contract-v2.md,
sections W0-W1a, and EM-005-M2-W1-support-consolidation-v1.md, section C2,
at base 684aa1b4be883603ebfaff207131582d72fe4987.
Reuse W1 and Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac.
No endpoint derivative, normalization, or exponential bound is a premise.
-/

open Set

namespace EnincaMath

/-- W1a: relative and absolute deviation, under the unchanged W0 hypotheses. -/
theorem positive_weight_deviation_control
    (Q : ℝ → ℝ) (u v β : ℝ)
    (hβ : 0 ≤ β)
    (hpos : ∀ x ∈ Icc (min u v) (max u v), 0 < Q x)
    (hcont : ContinuousOn Q (Icc (min u v) (max u v)))
    (hdiff : ∀ x ∈ Ioo (min u v) (max u v), DifferentiableAt ℝ Q x)
    (hbound : ∀ x ∈ Ioo (min u v) (max u v), |deriv Q x / Q x| ≤ β) :
    |Q v / Q u - 1| ≤ Real.exp (β * |v - u|) - 1 ∧
      |Q v - Q u| ≤ Q u * (Real.exp (β * |v - u|) - 1) := by
  have hu : 0 < Q u := hpos u ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨_, hlo, hhi⟩ :=
    positive_weight_multiplicative_control Q u v β hβ hpos hcont hdiff hbound
  have hplus := Real.add_one_le_exp (β * |v - u|)
  have hminus := Real.add_one_le_exp (-(β * |v - u|))
  have hr : |Q v / Q u - 1| ≤ Real.exp (β * |v - u|) - 1 := by
    apply abs_le.mpr
    constructor <;> linarith
  refine ⟨hr, ?_⟩
  rw [div_sub_one (ne_of_gt hu), abs_div, abs_of_pos hu] at hr
  simpa [mul_comm] using (div_le_iff hu).mp hr

end EnincaMath
