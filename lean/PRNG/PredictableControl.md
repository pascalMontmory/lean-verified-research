# PRNG/PredictableControl — source et preuves en Markdown

[Source Lean](PredictableControl.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `6be02f27f7332b78d8cd08b646ae1030f520d53cc166a8aefc05ecebb932ee9b`.
- Déclarations de ce fichier dans le catalogue : **9**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `PRNG.PredictableControl.conditional_mse_gain`
- `PRNG.PredictableControl.expectation_joint`
- `PRNG.PredictableControl.independent_pilot_preserves_mean`
- `PRNG.PredictableControl.innovation_centered`
- `PRNG.PredictableControl.path_control_zero`
- `PRNG.PredictableControl.path_preserves_mean`
- `PRNG.PredictableControl.predictable_control_zero`
- `PRNG.PredictableControl.predictable_preserves_mean`
- `PRNG.PredictableControl.raw_trace_law_preserved`

## Portée enregistrée

Exact conditional kernels give centered innovations and unbiased corrections with coefficients determined by the conditioning state. Independent-pilot and finite-path mean-preservation results, a one-transition conditional MSE bound, and preservation of the raw-trace pushforward by a postprocessing interface. No claim that a fitted Markov matrix is exact, that successive PRNG outputs are independent, or that local gains imply a whole-path variance gain.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.CertifiedControl

/-! Zero-mean corrections from actual conditional finite kernels. Conditioning
states may encode the whole past. No stationary law, mixing rate or independence
of successive PRNG outputs is inferred here. -/
open scoped BigOperators
namespace PRNG.PredictableControl
open FiniteLaw CertifiedControl

noncomputable def joint {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) : Law (α × β) where
  mass z := μ.mass z.1*(K z.1).mass z.2
  nonneg z := mul_nonneg (μ.nonneg z.1) ((K z.1).nonneg z.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,(K _).total,mul_one,μ.total]

theorem expectation_joint {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (f : α × β → ℝ) :
    expectation (joint μ K) f = expectation μ (fun x => expectation (K x) (fun y => f (x,y))) := by
  unfold expectation joint
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum,mul_assoc]

noncomputable def innovation {α β : Type*} [Fintype β]
    (K : α → Law β) (g : α → β → ℝ) (x : α) (y : β) :=
  g x y-expectation (K x) (g x)

theorem innovation_centered {α β : Type*} [Fintype β]
    (K : α → Law β) (g : α → β → ℝ) (x : α) :
    expectation (K x) (innovation K g x) = 0 := centered_expectation_zero _ _

theorem predictable_control_zero {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (g : α → β → ℝ) (b : α → ℝ) :
    expectation (joint μ K) (fun z => b z.1*innovation K g z.1 z.2) = 0 := by
  rw [expectation_joint]
  simp only [expectation_smul,innovation_centered,mul_zero]
  exact expectation_const μ 0

theorem predictable_preserves_mean {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (f : α × β → ℝ)
    (g : α → β → ℝ) (b : α → ℝ) :
    expectation (joint μ K) (fun z => f z-b z.1*innovation K g z.1 z.2) =
      expectation (joint μ K) f := by
  have h := preserves_mean (joint μ K) f _ 1 (predictable_control_zero μ K g b)
  unfold corrected at h
  simpa only [one_mul] using h

theorem independent_pilot_preserves_mean {α β : Type*} [Fintype α] [Fintype β]
    (π : Law α) (μ : Law β) (f z : β → ℝ) (b : α → ℝ)
    (hz : expectation μ z = 0) :
    expectation (product π μ) (fun s => f s.2-b s.1*z s.2) = expectation μ f := by
  have hzero : expectation (product π μ) (fun s => b s.1*z s.2) = 0 := by
    rw [expectation_product,hz,mul_zero]
  have hf : expectation (product π μ) (fun s => f s.2) = expectation μ f := by
    simpa only [one_mul,expectation_const] using
      expectation_product π μ (fun _ => 1) f
  have h := preserves_mean (product π μ) (fun s => f s.2) _ 1 hzero
  unfold corrected at h
  simpa only [one_mul,hf] using h

/-- A guarantee for one corrected transition; not a claim about a whole path's
variance, whose cross-time covariances must also be controlled. -/
theorem conditional_mse_gain {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (f : α × β → ℝ)
    (g : α → β → ℝ) (lo up : α → ℝ) (target : ℝ)
    (hl : ∀ x, 0 ≤ lo x) (hu : ∀ x, 0 < up x)
    (hC : ∀ x, lo x ≤ expectation (K x) (fun y => f (x,y)*innovation K g x y))
    (hV : ∀ x, expectation (K x) (fun y => (innovation K g x y)^2) ≤ up x) :
    mse (joint μ K) (fun z => f z-(lo z.1/up z.1)*innovation K g z.1 z.2) target ≤
      mse (joint μ K) f target-expectation μ (fun x => (lo x)^2/up x) := by
  have hlocal (x : α) := robust_gain (K x) (fun y => f (x,y)) (innovation K g x)
    target (lo x) (up x) (hl x) (hu x)
    (by simpa only [cross_moment_target_independent _ _ _ _ (innovation_centered K g x)] using hC x)
    (hV x)
  have h := expectation_mono μ _ _ hlocal
  unfold mse at h ⊢
  rw [expectation_joint,expectation_joint]
  have he : expectation μ (fun x => expectation (K x) (fun y => (f (x,y)-target)^2)-
      (lo x)^2/up x) =
      expectation μ (fun x => expectation (K x) (fun y => (f (x,y)-target)^2))-
      expectation μ (fun x => (lo x)^2/up x) := by
    simp [expectation,mul_sub,Finset.sum_sub_distrib]
  rw [he] at h
  exact h

theorem path_control_zero {Ω α β ι : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype ι]
    (ν : Law Ω) (μ : ι → Law α) (K : ι → α → Law β)
    (state : ι → Ω → α) (next : ι → Ω → β)
    (g : ι → α → β → ℝ) (b : ι → α → ℝ)
    (hlaw : ∀ t, map ν (fun s => (state t s,next t s)) = joint (μ t) (K t)) :
    expectation ν (fun s => ∑ t, b t (state t s)*innovation (K t) (g t) (state t s) (next t s)) = 0 := by
  rw [expectation_sum]
  apply Finset.sum_eq_zero
  intro t _
  have h := predictable_control_zero (μ t) (K t) (g t) (b t)
  rw [← hlaw t,expectation_map] at h
  exact h

theorem path_preserves_mean {Ω α β ι : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype ι]
    (ν : Law Ω) (μ : ι → Law α) (K : ι → α → Law β)
    (state : ι → Ω → α) (next : ι → Ω → β)
    (g : ι → α → β → ℝ) (b : ι → α → ℝ) (f : Ω → ℝ) (c : ℝ)
    (hlaw : ∀ t, map ν (fun s => (state t s,next t s)) = joint (μ t) (K t)) :
    expectation ν (corrected f
      (fun s => ∑ t, b t (state t s)*innovation (K t) (g t) (state t s) (next t s)) c) =
      expectation ν f :=
  preserves_mean ν f _ c (path_control_zero ν μ K state next g b hlaw)

/-- The first component retains the complete raw trace, for any deterministic
postprocessing function. This interface theorem does not audit an external API. -/
theorem raw_trace_law_preserved {Ω τ : Type*} [Fintype Ω] [Fintype τ]
    (ν : Law Ω) (raw : Ω → τ) (estimate : τ → ℝ) :
    map ν (fun s => ((raw s,estimate (raw s)) : τ × ℝ).1) = map ν raw := rfl

end PRNG.PredictableControl
````
