import PRNG.ConditionalAveraging
import PRNG.ExpectedShortfall

/-! Conditional integration of risk statistics preserves the original loss
distribution's probabilities and hinge objective. Taking quantiles of a
conditionally averaged loss instead would measure a different risk. -/
namespace PRNG.RiskConditioning
open FiniteLaw FiniteProbability CertifiedControl PredictableControl
open ConditionalAveraging ExpectedShortfall

theorem conditional_event_probability {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (E : α × β → Prop) :
    expectation μ (fun x => probability (K x) (fun y => E (x,y))) =
      probability (joint μ K) E := by
  classical
  unfold probability
  rw [expectation_joint]

noncomputable def conditionalObjective {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (L : α × β → ℝ) (p t : ℝ) : ℝ :=
  t+expectation μ (integrate K (fun s => hinge (L s) t))/(1-p)

theorem risk_objective_preserved {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (L : α × β → ℝ) (p t : ℝ) :
    conditionalObjective μ K L p t = objective (joint μ K) L p t := by
  unfold conditionalObjective objective
  rw [mean_preserved]

/-- Quantile conditions use the actual loss probabilities, including atoms. -/
theorem conditional_quantile_minimizes {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (L : α × β → ℝ) (p q : ℝ) (hp : p < 1)
    (hgt : expectation μ (fun x => probability (K x) (fun y => q < L (x,y))) ≤ 1-p)
    (hge : 1-p ≤ expectation μ (fun x => probability (K x) (fun y => q ≤ L (x,y))))
    (t : ℝ) : conditionalObjective μ K L p q ≤ conditionalObjective μ K L p t := by
  rw [conditional_event_probability μ K (fun s => q < L s)] at hgt
  rw [conditional_event_probability μ K (fun s => q ≤ L s)] at hge
  rw [risk_objective_preserved,risk_objective_preserved]
  exact quantile_minimizes (joint μ K) L p q hp hgt hge t

/-- Gain for estimating the positive-part expectation at a fixed threshold.
It is not a finite-sample error theorem for an adaptively fitted quantile. -/
theorem tail_mse_gain {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (L : α × β → ℝ) (t target : ℝ) :
    mse μ (integrate K (fun s => hinge (L s) t)) target =
      mse (joint μ K) (fun s => hinge (L s) t) target-
        removedVariance μ K (fun s => hinge (L s) t) := by
  linarith [mse_decomposition μ K (fun s => hinge (L s) t) target]

theorem event_variance {α : Type*} [Fintype α] (μ : Law α) (E : α → Prop)
    [DecidablePred E] :
    variance μ (fun s => if E s then 1 else 0) = probability μ E*(1-probability μ E) := by
  let p := probability μ E
  have he : expectation μ (fun s => if E s then (1:ℝ) else 0) = p := by
    dsimp only [p,probability]
    congr 1
    funext s
    by_cases h : E s <;> simp [h]
  have hpoint : (fun s => ((if E s then (1:ℝ) else 0)-p)^2) =
      (fun s => (1-2*p)*(if E s then 1 else 0)+p^2) := by
    funext s
    split_ifs <;> ring
  unfold variance
  rw [he,hpoint,expectation_add,expectation_smul,he,expectation_const]
  dsimp [p]
  ring

/-- Exact variance removed from a conditional tail-probability observation. -/
theorem event_removed_variance {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (E : α × β → Prop) [DecidablePred E] :
    removedVariance μ K (fun s => if E s then 1 else 0) =
      expectation μ (fun x => probability (K x) (fun y => E (x,y))*
        (1-probability (K x) (fun y => E (x,y)))) := by
  unfold removedVariance
  congr 1
  funext x
  exact event_variance (K x) (fun y => E (x,y))

/-- Convexity: averaging losses before applying the hinge underestimates
the original fixed-threshold objective. -/
theorem hinge_of_mean_le {α : Type*} [Fintype α] (μ : Law α) (L : α → ℝ) (t : ℝ) :
    hinge (expectation μ L) t ≤ expectation μ (fun s => hinge (L s) t) := by
  unfold hinge
  apply max_le
  · have h := expectation_mono μ (fun s => L s-t) (fun s => max (L s-t) 0)
      (fun s => le_max_left _ _)
    have he : expectation μ (fun s => L s-t) = expectation μ L-t := by
      simp [expectation,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,μ.total]
    rw [he] at h
    exact h
  · exact expectation_nonneg μ _ (fun s => le_max_right _ _)

theorem averaging_losses_underestimates {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (L : α × β → ℝ) (p t : ℝ) (hp : p < 1) :
    objective μ (integrate K L) p t ≤ conditionalObjective μ K L p t := by
  unfold objective conditionalObjective
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (le_of_lt (sub_pos.mpr hp))
  exact expectation_mono μ _ _ (fun x => hinge_of_mean_le (K x) (fun y => L (x,y)) t)

theorem collapsed_loss_risk_example :
    objective atomLaw loss (17/20) 0 = 20/3 ∧
      objective atomLaw (fun _ => expectation atomLaw loss) (17/20) 1 = 1 := by
  constructor
  · exact atom_example_es
  · norm_num [objective,expectation,atomLaw,loss,hinge,Fin.sum_univ_succ]

/-- With an atom at the quantile, averaging all losses greater than or equal
to that quantile can understate ES. Fractional mass at the quantile matters. -/
theorem inclusive_tail_is_different :
    expectation atomLaw (fun i => if 0 ≤ loss i then loss i else 0)/
      probability atomLaw (fun i => 0 ≤ loss i) = 1 ∧
      (1:ℝ) < objective atomLaw loss (17/20) 0 := by
  norm_num [expectation,probability,atomLaw,loss,objective,hinge,Fin.sum_univ_succ]

end PRNG.RiskConditioning
