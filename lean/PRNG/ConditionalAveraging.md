# PRNG/ConditionalAveraging — source et preuves en Markdown

[Source Lean](ConditionalAveraging.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `3cd9c25966ea50bd13d8cc91d99f66d11e3286fb41f008bbbc514c401d7c6fdd`.
- Déclarations de ce fichier dans le catalogue : **7**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.ConditionalAveraging.conditional_budget_formula`
- `PRNG.ConditionalAveraging.innovation_correction_eq`
- `PRNG.ConditionalAveraging.mean_preserved`
- `PRNG.ConditionalAveraging.mse_decomposition`
- `PRNG.ConditionalAveraging.mse_nonincrease`
- `PRNG.ConditionalAveraging.removed_variance_nonneg`
- `PRNG.ConditionalAveraging.variance_decomposition`

## Portée enregistrée

Classical finite conditional Monte Carlo: exact mean preservation, MSE and variance decomposition, nonnegative removed conditional variance, relation to an innovation control, and integer budget formula for uncorrelated replications. No automatic whole-chain variance reduction.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.PredictableControl
import PRNG.DrawBudget

/-! Finite conditional Monte Carlo (Rao--Blackwellization). These are classical
identities formalized for the same kernel interface as our Markov controls.
No whole-chain variance reduction is inferred from a one-transition gain. -/
namespace PRNG.ConditionalAveraging
open FiniteLaw CertifiedControl PredictableControl DrawBudget

noncomputable def integrate {α β : Type*} [Fintype β]
    (K : α → Law β) (f : α × β → ℝ) (x : α) : ℝ :=
  expectation (K x) (fun y => f (x,y))

noncomputable def removedVariance {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (f : α × β → ℝ) : ℝ :=
  expectation μ (fun x => variance (K x) (fun y => f (x,y)))

theorem mean_preserved {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (f : α × β → ℝ) :
    expectation μ (integrate K f) = expectation (joint μ K) f :=
  (expectation_joint μ K f).symm

theorem removed_variance_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (f : α × β → ℝ) :
    0 ≤ removedVariance μ K f :=
  expectation_nonneg μ _ (fun x => variance_nonneg (K x) _)

theorem mse_decomposition {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (f : α × β → ℝ) (target : ℝ) :
    mse (joint μ K) f target = mse μ (integrate K f) target+removedVariance μ K f := by
  unfold mse
  rw [expectation_joint]
  simp only [mse_bias_variance,expectation_add,integrate,removedVariance]
  ring

theorem variance_decomposition {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (f : α × β → ℝ) :
    variance (joint μ K) f = variance μ (integrate K f)+removedVariance μ K f := by
  have h := mse_decomposition μ K f (expectation (joint μ K) f)
  rw [centered_mse, ← mean_preserved μ K f, centered_mse] at h
  exact h

theorem mse_nonincrease {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (f : α × β → ℝ) (target : ℝ) :
    mse μ (integrate K f) target ≤ mse (joint μ K) f target := by
  rw [mse_decomposition]
  linarith [removed_variance_nonneg μ K f]

/-- Exact integration is a unit-weight innovation correction. -/
theorem innovation_correction_eq {α β : Type*} [Fintype β]
    (K : α → Law β) (f : α × β → ℝ) (x : α) (y : β) :
    f (x,y)-innovation K (fun a b => f (a,b)) x y = integrate K f x := by
  unfold innovation integrate
  ring

/-- The amplitude ratio is exact for uncorrelated unbiased replications.
Use a covariance-aware amplitude instead for successive chain observations. -/
theorem conditional_budget_formula {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (f : α × β → ℝ) (N : ℕ)
    (hV : 0 < variance (joint μ K) f) :
    matchBudget N (variance (joint μ K) f) (variance μ (integrate K f)) =
      max 1 ⌈(N:ℝ)*(1-removedVariance μ K f/variance (joint μ K) f)⌉₊ := by
  have he : variance μ (integrate K f) = variance (joint μ K) f-removedVariance μ K f := by
    linarith [variance_decomposition μ K f]
  rw [he]
  exact gain_fraction_formula N _ _ hV

end PRNG.ConditionalAveraging
````
