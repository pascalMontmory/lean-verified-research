# PRNG/FiniteProbability — source et preuves en Markdown

[Source Lean](FiniteProbability.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `6928007228b54813454b4642da1cf6c8483a9c63ef4c9f3684a40938df071d4e`.
- Déclarations de ce fichier dans le catalogue : **6**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `PRNG.FiniteProbability.bonferroni`
- `PRNG.FiniteProbability.chebyshev_mse`
- `PRNG.FiniteProbability.markov_bound`
- `PRNG.FiniteProbability.probability_le_one`
- `PRNG.FiniteProbability.probability_nonneg`
- `PRNG.FiniteProbability.union_bound`

## Portée enregistrée

Finite-law Markov inequality, Chebyshev bound including bias, union bound and Bonferroni with supplied individual error probabilities. No Gaussian calibration or Hoeffding theorem.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.FiniteLaw
import Mathlib.Tactic.FieldSimp

/-! Finite-law event bounds. Independence is not required for these bounds. -/
open scoped BigOperators
namespace PRNG.FiniteProbability
open FiniteLaw

noncomputable def probability {α : Type*} [Fintype α] (μ : Law α) (E : α → Prop) : ℝ := by
  classical
  exact expectation μ (fun x => if E x then 1 else 0)

theorem probability_nonneg {α : Type*} [Fintype α] (μ : Law α) (E : α → Prop) :
    0 ≤ probability μ E := by
  classical
  apply expectation_nonneg
  intro x
  split_ifs <;> norm_num

theorem probability_le_one {α : Type*} [Fintype α] (μ : Law α) (E : α → Prop) :
    probability μ E ≤ 1 := by
  classical
  have h := expectation_mono μ (fun x => if E x then (1:ℝ) else 0) (fun _ => 1)
    (fun x => by dsimp; split_ifs <;> norm_num)
  simpa [probability, expectation_const] using h

theorem markov_bound {α : Type*} [Fintype α] (μ : Law α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (t : ℝ) (ht : 0 < t) :
    probability μ (fun x => t ≤ f x) ≤ expectation μ f / t := by
  classical
  have h := expectation_mono μ
    (fun x => t * (if t ≤ f x then (1:ℝ) else 0)) f (by
      intro x
      dsimp
      split_ifs with h
      · simpa using h
      · simpa using hf x)
  rw [expectation_smul] at h
  exact (le_div_iff ht).mpr (by simpa [probability, mul_comm] using h)

theorem chebyshev_mse {α : Type*} [Fintype α] (μ : Law α) (f : α → ℝ)
    (target ε : ℝ) (hε : 0 < ε) :
    probability μ (fun x => ε ≤ |f x - target|) ≤
      (variance μ f + (expectation μ f - target)^2) / ε^2 := by
  have he : (fun x => ε ≤ |f x - target|) =
      (fun x => ε^2 ≤ (f x - target)^2) := by
    funext x
    apply propext
    constructor
    · intro h
      nlinarith [sq_abs (f x - target)]
    · intro h
      nlinarith [sq_abs (f x - target), abs_nonneg (f x - target)]
  rw [he, ← mse_bias_variance μ f target]
  exact markov_bound μ _ (fun x => sq_nonneg _) _ (sq_pos_of_pos hε)

theorem union_bound {α ι : Type*} [Fintype α] [Fintype ι]
    (μ : Law α) (E : ι → α → Prop) :
    probability μ (fun x => ∃ i, E i x) ≤ ∑ i, probability μ (E i) := by
  classical
  unfold probability expectation
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
  by_cases h : ∃ i, E i x
  · simp only [if_pos h]
    obtain ⟨i, hi⟩ := h
    have hle := Finset.single_le_sum (f := fun i => if E i x then (1:ℝ) else 0)
      (fun j _ => by dsimp; split_ifs <;> norm_num) (Finset.mem_univ i)
    simpa [hi] using hle
  · simp only [if_neg h]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

theorem bonferroni {α : Type*} [Fintype α] (μ : Law α) (m : ℕ) (hm : 0 < m)
    (E : Fin m → α → Prop) (αlevel : ℝ)
    (h : ∀ i, probability μ (E i) ≤ αlevel / m) :
    probability μ (fun x => ∃ i, E i x) ≤ αlevel := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  calc
    _ ≤ ∑ i, probability μ (E i) := union_bound μ E
    _ ≤ ∑ _ : Fin m, αlevel / m := Finset.sum_le_sum fun i _ => h i
    _ = αlevel := by simp; field_simp

end PRNG.FiniteProbability
````
