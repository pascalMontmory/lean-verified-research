# PRNG/FiniteSupport — source et preuves en Markdown

[Source Lean](FiniteSupport.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `69755fa0122778974ec6971aa5faa2f7a675478e8df159f9e8a99d2a73b4d89a`.
- Déclarations de ce fichier dans le catalogue : **7**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.FiniteSupport.finite_stream_equality`
- `PRNG.FiniteSupport.hash_collision`
- `PRNG.FiniteSupport.image_card_le`
- `PRNG.FiniteSupport.support_event`
- `PRNG.FiniteSupport.support_tv_lower_bound`
- `PRNG.FiniteSupport.truncated_output_collision`
- `PRNG.FiniteSupport.uniform_event`

## Portée enregistrée

Finite image cardinality, uniform event mass, support-dependent TV lower bound, finite hash pigeonhole obstruction and pointwise finite-stream equality. No claim of an actual SHA collision.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.FiniteProbability
import Mathlib.Data.Fintype.Card

/-! Finite seed support and the logical limits of output/hash comparisons. -/
open scoped BigOperators
namespace PRNG.FiniteSupport
open FiniteLaw FiniteProbability

noncomputable def uniform (n : ℕ) (hn : 0 < n) : Law (Fin n) where
  mass _ := 1/n
  nonneg _ := by positivity
  total := by
    have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp
    field_simp

theorem image_card_le {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    (Finset.univ.image f).card ≤ Fintype.card α := by
  simpa using Finset.card_image_le (s := Finset.univ) (f := f)

theorem uniform_event (n : ℕ) (hn : 0 < n) (S : Finset (Fin n)) :
    probability (uniform n hn) (fun x => x ∈ S) = (S.card:ℝ)/n := by
  unfold probability expectation uniform
  simp [mul_ite, Finset.sum_ite_mem, div_eq_mul_inv]

theorem support_event {n : ℕ} (μ : Law (Fin n)) (S : Finset (Fin n))
    (hS : ∀ x, x ∉ S → μ.mass x = 0) :
    probability μ (fun x => x ∈ S) = 1 := by
  unfold probability expectation
  calc
    _ = ∑ x, μ.mass x := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x ∈ S
      · simp [h]
      · simp [h, hS x h]
    _ = 1 := μ.total

theorem support_tv_lower_bound {n : ℕ} (hn : 0 < n) (μ : Law (Fin n))
    (S : Finset (Fin n)) (hS : ∀ x, x ∉ S → μ.mass x = 0) :
    1-(S.card:ℝ)/n ≤ tv μ (uniform n hn) := by
  classical
  have h := expectation_tv_bound μ (uniform n hn)
    (fun x => @ite ℝ (x ∈ S) (Classical.propDecidable _) 1 0) 0 1
    (fun x => by dsimp; split_ifs <;> norm_num)
    (fun x => by dsimp; split_ifs <;> norm_num)
  have he : |probability μ (fun x => x ∈ S) - probability (uniform n hn) (fun x => x ∈ S)|
      ≤ tv μ (uniform n hn) := by simpa [probability] using h
  rw [support_event μ S hS, uniform_event] at he
  have h' := le_abs_self (1-(S.card:ℝ)/n)
  nlinarith

/-- A shorter finite hash space cannot injectively represent all inputs. -/
theorem hash_collision {α β : Type*} [Fintype α] [Fintype β]
    (hash : α → β) (hcard : Fintype.card β < Fintype.card α) :
    ∃ x y, x ≠ y ∧ hash x = hash y := by
  classical
  by_contra h
  have hi : Function.Injective hash := by
    intro x y heq
    by_contra hxy
    exact h ⟨x, y, hxy, heq⟩
  exact (not_le_of_gt hcard) (Fintype.card_le_of_injective hash hi)

theorem finite_stream_equality {n : ℕ} {α : Type*} (x y : Fin n → α)
    (h : ∀ i, x i = y i) : x = y := funext h

theorem truncated_output_collision : (0:ℕ)/2 = 1/2 ∧ (0:ℕ) ≠ 1 := by decide

end PRNG.FiniteSupport
````
