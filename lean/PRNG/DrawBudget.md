# PRNG/DrawBudget — source et preuves en Markdown

[Source Lean](DrawBudget.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `af0ef6e877c67458c93d703942c4896eb03b42d7bcdf4cc2f869b3da9490c74d`.
- Déclarations de ce fichier dans le catalogue : **14**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `PRNG.DrawBudget.gain_fraction_formula`
- `PRNG.DrawBudget.match_budget_formula`
- `PRNG.DrawBudget.match_budget_no_more`
- `PRNG.DrawBudget.match_budget_sufficient`
- `PRNG.DrawBudget.raw_draws_saved`
- `PRNG.DrawBudget.required_le_iff`
- `PRNG.DrawBudget.required_mse`
- `PRNG.DrawBudget.required_positive`
- `PRNG.DrawBudget.required_probability`
- `PRNG.DrawBudget.required_rounding_bound`
- `PRNG.DrawBudget.required_sufficient`
- `PRNG.DrawBudget.sufficient_work_gain`
- `PRNG.DrawBudget.tenfold_example`
- `PRNG.DrawBudget.work_improves_iff`

## Portée enregistrée

Minimal positive integer budget for a supplied A/n MSE envelope, rounding, equal-envelope sample savings, a failure-probability bound, and costs including setup and per-replicate raw draw counts. The budget is fixed before sampling. Equal envelopes do not imply equal unknown actual errors.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.MeanSquareSampling
import PRNG.FiniteProbability
import Mathlib.Data.Real.Archimedean

/-! Integer budgets for a supplied MSE envelope A/n. Budgets are fixed before
production sampling. No validity of a data-dependent stopping rule is claimed. -/
open scoped BigOperators
namespace PRNG.DrawBudget
open FiniteLaw CertifiedControl MeanSquareSampling

noncomputable def required (A toleranceSquared : ℝ) : ℕ :=
  max 1 ⌈A/toleranceSquared⌉₊

theorem required_positive (A δ : ℝ) : 0 < required A δ := by
  unfold required
  omega

theorem required_sufficient (A δ : ℝ) (hδ : 0 < δ) :
    A/(required A δ : ℝ) ≤ δ := by
  have hm : (0:ℝ) < required A δ := by exact_mod_cast required_positive A δ
  have hceil : A/δ ≤ (required A δ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈A/δ⌉₊))
  apply (div_le_iff hm).mpr
  nlinarith [(div_le_iff hδ).mp hceil]

/-- Minimal among positive integers satisfying this particular envelope. -/
theorem required_le_iff (A δ : ℝ) (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
    required A δ ≤ n ↔ A/(n:ℝ) ≤ δ := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  unfold required
  rw [max_le_iff, Nat.ceil_le]
  constructor
  · intro h
    apply (div_le_iff hnR).mpr
    nlinarith [(div_le_iff hδ).mp h.2]
  · intro h
    constructor
    · omega
    · apply (div_le_iff hδ).mpr
      nlinarith [(div_le_iff hnR).mp h]

theorem required_rounding_bound (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) :
    (required A δ : ℝ) ≤ A/δ+1 := by
  have hx : 0 ≤ A/δ := div_nonneg hA (le_of_lt hδ)
  have hc := Nat.ceil_lt_add_one hx
  unfold required
  rcases le_total 1 ⌈A/δ⌉₊ with h | h
  · rw [max_eq_right h]
    exact le_of_lt hc
  · rw [max_eq_left h]
    norm_num
    exact hx

theorem required_mse {Ω : Type*} [Fintype Ω] (μ : Law Ω)
    (A δ target : ℝ) (hδ : 0 < δ) (X : Fin (required A δ) → Ω → ℝ)
    (hrow : ∀ i, (∑ j, expectation μ (fun s => (X i s-target)*(X j s-target))) ≤ A) :
    mse μ (average (required A δ) X) target ≤ δ :=
  (mse_row_bound μ _ (required_positive A δ) X target A hrow).trans
    (required_sufficient A δ hδ)

/-- Choose delta = alpha * epsilon^2 for an explicit failure-probability bound. -/
theorem required_probability {Ω : Type*} [Fintype Ω] (μ : Law Ω)
    (A α ε target : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (X : Fin (required A (α*ε^2)) → Ω → ℝ)
    (hrow : ∀ i, (∑ j, expectation μ (fun s => (X i s-target)*(X j s-target))) ≤ A) :
    FiniteProbability.probability μ
      (fun s => ε ≤ |average (required A (α*ε^2)) X s-target|) ≤ α := by
  have hm := required_mse μ A (α*ε^2) target (mul_pos hα (sq_pos_of_pos hε)) X hrow
  have hp := FiniteProbability.chebyshev_mse μ (average (required A (α*ε^2)) X) target ε hε
  rw [← mse_bias_variance] at hp
  apply hp.trans
  apply (div_le_iff (sq_pos_of_pos hε)).mpr
  exact hm

/-- Match the certified envelope Aold/N, not an unknown actual old error. -/
noncomputable def matchBudget (N : ℕ) (Aold Anew : ℝ) : ℕ :=
  required Anew (Aold/N)

theorem match_budget_formula (N : ℕ) (Aold Anew : ℝ) :
    matchBudget N Aold Anew = max 1 ⌈(N:ℝ)*Anew/Aold⌉₊ := by
  unfold matchBudget required
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem match_budget_sufficient (N : ℕ) (hN : 0 < N)
    (Aold Anew : ℝ) (hA : 0 < Aold) :
    Anew/(matchBudget N Aold Anew : ℝ) ≤ Aold/N := by
  apply required_sufficient
  exact div_pos hA (by exact_mod_cast hN)

theorem match_budget_no_more (N : ℕ) (hN : 0 < N)
    (Aold Anew : ℝ) (hA : 0 < Aold) (hgain : Anew ≤ Aold) :
    matchBudget N Aold Anew ≤ N := by
  apply (required_le_iff Anew (Aold/N) (div_pos hA (by exact_mod_cast hN)) N hN).mpr
  exact div_le_div_of_nonneg_right hgain (by positivity)

theorem gain_fraction_formula (N : ℕ) (V G : ℝ) (hV : 0 < V) :
    matchBudget N V (V-G) = max 1 ⌈(N:ℝ)*(1-G/V)⌉₊ := by
  rw [match_budget_formula]
  congr 2
  field_simp

theorem work_improves_iff (N M : ℕ) (base overhead setup : ℝ) :
    setup+(M:ℝ)*(base+overhead) < (N:ℝ)*base ↔
      setup+(M:ℝ)*overhead < ((N:ℝ)-(M:ℝ))*base := by
  constructor <;> intro h <;> nlinarith

/-- Includes rounding and fixed pilot/setup work. -/
theorem sufficient_work_gain (A δ base overhead setup oldWork : ℝ)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hc : 0 ≤ base+overhead)
    (hgain : setup+(A/δ+1)*(base+overhead) < oldWork) :
    setup+(required A δ : ℝ)*(base+overhead) < oldWork := by
  have h := mul_le_mul_of_nonneg_right (required_rounding_bound A δ hA hδ) hc
  linarith

/-- Per-replicate raw draw counts may differ; fixed setup draws must be counted. -/
theorem raw_draws_saved (N M dOld dNew setupDraws : ℕ)
    (h : setupDraws+M*dNew ≤ N*dOld) :
    (N*dOld-(setupDraws+M*dNew))+(setupDraws+M*dNew) = N*dOld :=
  Nat.sub_add_cancel h

theorem tenfold_example : matchBudget 1000 10 1 = 100 := by
  rw [match_budget_formula]
  norm_num
  exact_mod_cast (Nat.ceil_natCast (α := ℝ) 100)

end PRNG.DrawBudget
````
