# PRNG/LawOperations — source et preuves en Markdown

[Source Lean](LawOperations.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `96de5431db34357b072684843d16542d8d0bc1a808281289432308d61e21f47a`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.FiniteLaw.expectation_bind`
- `PRNG.FiniteLaw.expectation_map`
- `PRNG.FiniteLaw.expectation_point`
- `PRNG.FiniteLaw.expectation_product`
- `PRNG.FiniteLaw.expectation_sum`

## Portée enregistrée

Finite pushforward and product laws, with exact expectation identities. No assumption of generator independence is inserted.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.FiniteKernel
import Mathlib.Data.Fintype.BigOperators

/-! Pushforwards and product laws on explicit finite probability spaces. -/
open scoped BigOperators
namespace PRNG.FiniteLaw

noncomputable def point {α : Type*} [Fintype α] (s : α) : Law α := by
  classical
  exact {
    mass := fun x => if x = s then 1 else 0
    nonneg := fun x => by dsimp; split_ifs <;> norm_num
    total := by simp}

noncomputable def map {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (f : α → β) : Law β := bind μ (fun x => point (f x))

noncomputable def product {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (ν : Law β) : Law (α × β) where
  mass z := μ.mass z.1 * ν.mass z.2
  nonneg z := mul_nonneg (μ.nonneg z.1) (ν.nonneg z.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ν.total, mul_one, μ.total]

theorem expectation_point {α : Type*} [Fintype α] (s : α) (f : α → ℝ) :
    expectation (point s) f = f s := by
  classical
  simp [point, expectation]

theorem expectation_bind {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (f : β → ℝ) :
    expectation (bind μ K) f = expectation μ (fun x => expectation (K x) f) := by
  unfold expectation bind
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem expectation_map {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (g : α → β) (f : β → ℝ) :
    expectation (map μ g) f = expectation μ (fun x => f (g x)) := by
  rw [map, expectation_bind]
  simp only [expectation_point]

theorem expectation_product {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (ν : Law β) (f : α → ℝ) (g : β → ℝ) :
    expectation (product μ ν) (fun z => f z.1 * g z.2) =
      expectation μ f * expectation ν g := by
  unfold expectation product
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem expectation_sum {α ι : Type*} [Fintype α] [Fintype ι]
    (μ : Law α) (f : ι → α → ℝ) :
    expectation μ (fun x => ∑ i, f i x) = ∑ i, expectation μ (f i) := by
  unfold expectation
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end PRNG.FiniteLaw
````
