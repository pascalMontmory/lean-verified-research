# PRNG/KernelControlBias — source et preuves en Markdown

[Source Lean](KernelControlBias.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `0b809ce6f786c58fe988d6205e06d2071ffe9a938130ec5a91b63367a4bd72f7`.
- Déclarations de ce fichier dans le catalogue : **2**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `PRNG.KernelControlBias.conditional_bias_bound`
- `PRNG.KernelControlBias.conditional_centering_bias`

## Portée enregistrée

Exact bias identity and total-variation bound when an innovation is centered with an approximate conditional kernel. The underlying sampling law is unchanged. No empirical kernel-error bound or asymptotic approximation is supplied.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.PredictableControl

/-! Quantify the bias when the control is centered using an approximate kernel.
An empirical transition matrix is not silently treated as the true kernel. -/
open scoped BigOperators
namespace PRNG.KernelControlBias
open FiniteLaw CertifiedControl PredictableControl

theorem conditional_centering_bias {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K L : α → Law β) (f : α × β → ℝ)
    (g : α → β → ℝ) (b : α → ℝ) :
    expectation (joint μ K) (fun z => f z-b z.1*innovation L g z.1 z.2)-
      expectation (joint μ K) f =
      expectation μ (fun x => b x*(expectation (L x) (g x)-expectation (K x) (g x))) := by
  rw [expectation_joint,expectation_joint]
  have h (x : α) := centering_error (K x) (fun y => f (x,y)) (g x)
    (expectation (L x) (g x)) (b x)
  calc
    _ = expectation μ (fun x =>
        expectation (K x) (fun y => f (x,y)-b x*innovation L g x y)-
        expectation (K x) (fun y => f (x,y))) := by
      simp [expectation,mul_sub,Finset.sum_sub_distrib]
    _ = _ := by
      congr 1
      funext x
      exact h x

theorem conditional_bias_bound {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K L : α → Law β) (f : α × β → ℝ)
    (g : α → β → ℝ) (b lower upper : α → ℝ)
    (hglo : ∀ x y, lower x ≤ g x y) (hghi : ∀ x y, g x y ≤ upper x) :
    |expectation (joint μ K) (fun z => f z-b z.1*innovation L g z.1 z.2)-
      expectation (joint μ K) f| ≤
      expectation μ (fun x => |b x| * (upper x-lower x)*tv (L x) (K x)) := by
  rw [conditional_centering_bias]
  unfold expectation
  calc
    _ ≤ ∑ x, |μ.mass x*(b x*(expectation (L x) (g x)-expectation (K x) (g x)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul,abs_of_nonneg (μ.nonneg x),abs_mul]
      apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
      have h := mul_le_mul_of_nonneg_left
        (expectation_tv_bound (L x) (K x) (g x) (lower x) (upper x) (hglo x) (hghi x))
        (abs_nonneg (b x))
      simpa only [mul_assoc] using h

end PRNG.KernelControlBias
````
