# PRNG/MarkovDrawBudget — source et preuves en Markdown

[Source Lean](MarkovDrawBudget.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `01ab30c2f6d0e8e2bded844780e6978d486472e29d28a3d2584d9deaf781955f`.
- Déclarations de ce fichier dans le catalogue : **10**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.MarkovDrawBudget.amplitude_nonneg`
- `PRNG.MarkovDrawBudget.amplitude_positive`
- `PRNG.MarkovDrawBudget.control_budget_formula`
- `PRNG.MarkovDrawBudget.corrected_budget_no_more`
- `PRNG.MarkovDrawBudget.correlation_erases_gain_example`
- `PRNG.MarkovDrawBudget.correlation_penalty_example`
- `PRNG.MarkovDrawBudget.geometric_variance_bound`
- `PRNG.MarkovDrawBudget.planned_mse_bound`
- `PRNG.MarkovDrawBudget.same_rate_example`
- `PRNG.MarkovDrawBudget.same_rate_gain_formula`

## Portée enregistrée

Geometric covariance envelope connected to integer budgets, bias allowance and comparisons with distinct before/after covariance rates. Exact numerical parameter witnesses show that stronger dependence can erase a marginal variance gain. Empirical gaps are not covariance certificates.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.DrawBudget
import PRNG.VarianceBounds

/-! Convert a certified covariance envelope into an integer sampling budget.
The rate r bounds actual covariances. An empirical transition-matrix gap is
not a certificate for this hypothesis, including after a control correction. -/
open scoped BigOperators
namespace PRNG.MarkovDrawBudget
open FiniteLaw CertifiedControl DrawBudget

noncomputable def amplitude (v r : ℝ) : ℝ := v*((1+r)/(1-r))

theorem amplitude_nonneg (v r : ℝ) (hv : 0 ≤ v) (hr : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ amplitude v r := by
  unfold amplitude
  exact mul_nonneg hv (div_nonneg (by linarith) (by linarith))

theorem amplitude_positive (v r : ℝ) (hv : 0 < v) (hr : 0 ≤ r) (hr1 : r < 1) :
    0 < amplitude v r := by
  unfold amplitude
  exact mul_pos hv (div_pos (by linarith) (by linarith))

theorem geometric_variance_bound (N v r V : ℝ) (hN : 0 < N) (hv : 0 ≤ v)
    (hr : 0 ≤ r) (hr1 : r < 1) (k : ℕ) (w c : ℕ → ℝ)
    (hw0 : ∀ h ∈ Finset.range k, 0 ≤ w h)
    (hw1 : ∀ h ∈ Finset.range k, w h ≤ 1)
    (hc : ∀ h ∈ Finset.range k, c h ≤ v*r^(h+1))
    (hV : V = (v+2*∑ h ∈ Finset.range k, w h*c h)/N) :
    V ≤ amplitude v r/N := by
  have h := VarianceBounds.covariance_variance_bound N v r V hN hv hr hr1 k w c hw0 hw1 hc hV
  calc
    V ≤ (v/N)*((1+r)/(1-r)) := h
    _ = amplitude v r/N := by unfold amplitude; ring

/-- Finite MSE guarantee, with bias accounted for separately. The variance
envelope can be supplied by geometric_variance_bound or a complete row bound. -/
theorem planned_mse_bound {Ω : Type*} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ)
    (A δ target B : ℝ)
    (hδ : B^2 < δ) (hb : |expectation μ f-target| ≤ B)
    (hV : variance μ f ≤ A/(required A (δ-B^2):ℝ)) :
    mse μ f target ≤ δ := by
  have hbudget := required_sufficient A (δ-B^2) (sub_pos.mpr hδ)
  have ha := abs_nonneg (expectation μ f-target)
  have hs : (expectation μ f-target)^2 ≤ B^2 := by
    nlinarith [sq_abs (expectation μ f-target)]
  unfold mse
  rw [mse_bias_variance]
  linarith

/-- Compare equal certified MSE envelopes, with a possibly different rate
after correction. This is not a comparison of unknown actual errors. -/
theorem control_budget_formula (N : ℕ) (v gain rOld rNew : ℝ) :
    matchBudget N (amplitude v rOld) (amplitude (v-gain) rNew) =
      max 1 ⌈(N:ℝ)*((v-gain)*((1+rNew)/(1-rNew)))/
        (v*((1+rOld)/(1-rOld)))⌉₊ := by
  rw [match_budget_formula]
  rfl

theorem same_rate_gain_formula (N : ℕ) (v gain r : ℝ)
    (hv : 0 < v) (hr : 0 ≤ r) (hr1 : r < 1) :
    matchBudget N (amplitude v r) (amplitude (v-gain) r) =
      max 1 ⌈(N:ℝ)*(1-gain/v)⌉₊ := by
  rw [control_budget_formula]
  have hp : 0 < 1+r := by linarith
  have hm : 0 < 1-r := sub_pos.mpr hr1
  congr 2
  field_simp [ne_of_gt hp, ne_of_gt hm, ne_of_gt hv]
  ring

theorem corrected_budget_no_more (N : ℕ) (hN : 0 < N) (v gain rOld rNew : ℝ)
    (hv : 0 < v) (hr : 0 ≤ rOld) (hr1 : rOld < 1)
    (hgain : amplitude (v-gain) rNew ≤ amplitude v rOld) :
    matchBudget N (amplitude v rOld) (amplitude (v-gain) rNew) ≤ N :=
  match_budget_no_more N hN _ _ (amplitude_positive v rOld hv hr hr1) hgain

/-- Exact parameter witnesses, not measurements of a deployed generator. -/
theorem same_rate_example :
    matchBudget 1000 (amplitude 10 (1/3)) (amplitude 1 (1/3)) = 100 := by
  rw [match_budget_formula]
  norm_num [amplitude]
  exact_mod_cast (Nat.ceil_natCast (α := ℝ) 100)

theorem correlation_penalty_example :
    matchBudget 1000 (amplitude 10 (1/3)) (amplitude 1 (9/10)) = 950 := by
  rw [match_budget_formula]
  norm_num [amplitude]
  exact_mod_cast (Nat.ceil_natCast (α := ℝ) 950)

theorem correlation_erases_gain_example :
    matchBudget 1000 (amplitude 10 (1/3)) (amplitude 1 (19/20)) = 1950 := by
  rw [match_budget_formula]
  norm_num [amplitude]
  exact_mod_cast (Nat.ceil_natCast (α := ℝ) 1950)

end PRNG.MarkovDrawBudget
````
