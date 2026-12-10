# PRNG/TransitionFlow — source et preuves en Markdown

[Source Lean](TransitionFlow.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `0312b03085b184704118dbc4ac1c5c28f8bb2789b598ed2131a76574127ff4b6`.
- Déclarations de ce fichier dans le catalogue : **6**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.TransitionFlow.column_sum`
- `PRNG.TransitionFlow.endpoint_coordinate_bound`
- `PRNG.TransitionFlow.endpoint_identity`
- `PRNG.TransitionFlow.endpoint_l1_bound`
- `PRNG.TransitionFlow.normalized_flow_bound`
- `PRNG.TransitionFlow.row_sum`

## Portée enregistrée

Empirical transition row/column counts, endpoint cancellation, coordinate and total-variation bounds. This identity is not evidence of stochastic mixing.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TACM 2.0 T5: empirical flow balance is an endpoint identity, not mixing. -/

open scoped BigOperators

namespace PRNG.TransitionFlow

noncomputable def departures {α : Type*} [DecidableEq α] (y : ℕ → α) (n : ℕ) (j : α) : ℝ :=
  ∑ t ∈ Finset.range n, if y t = j then 1 else 0

noncomputable def arrivals {α : Type*} [DecidableEq α] (y : ℕ → α) (n : ℕ) (j : α) : ℝ :=
  ∑ t ∈ Finset.range n, if y (t+1) = j then 1 else 0

noncomputable def count {α : Type*} [DecidableEq α]
    (y : ℕ → α) (n : ℕ) (i j : α) : ℝ :=
  ∑ t ∈ Finset.range n, if y t = i ∧ y (t+1) = j then 1 else 0

theorem row_sum {α : Type*} [Fintype α] [DecidableEq α]
    (y : ℕ → α) (n : ℕ) (i : α) : (∑ j, count y n i j) = departures y n i := by
  unfold count departures
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : y t = i <;> simp [h]

theorem column_sum {α : Type*} [Fintype α] [DecidableEq α]
    (y : ℕ → α) (n : ℕ) (j : α) : (∑ i, count y n i j) = arrivals y n j := by
  unfold count arrivals
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : y (t+1) = j <;> simp [h]

theorem endpoint_identity {α : Type*} [DecidableEq α]
    (y : ℕ → α) (n : ℕ) (j : α) :
    arrivals y n j - departures y n j =
      (if y n = j then (1:ℝ) else 0) - (if y 0 = j then 1 else 0) := by
  induction n with
  | zero => simp [arrivals, departures]
  | succ n ih =>
    simp only [arrivals, departures, Finset.sum_range_succ] at ih ⊢
    linarith

theorem endpoint_coordinate_bound {α : Type*} [DecidableEq α]
    (y : ℕ → α) (n : ℕ) (j : α) : |arrivals y n j - departures y n j| ≤ 1 := by
  rw [endpoint_identity]
  split_ifs <;> norm_num

theorem endpoint_l1_bound {α : Type*} [Fintype α] [DecidableEq α]
    (y : ℕ → α) (n : ℕ) : (∑ j, |arrivals y n j - departures y n j|) ≤ 2 := by
  calc
    _ ≤ ∑ j, ((if y n = j then (1:ℝ) else 0) + (if y 0 = j then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [endpoint_identity]
      split_ifs <;> norm_num
    _ = 2 := by simp [Finset.sum_add_distrib]; norm_num

theorem normalized_flow_bound {α : Type*} [Fintype α] [DecidableEq α]
    (y : ℕ → α) (n : ℕ) (hn : 0 < n) :
    (∑ j, |arrivals y n j - departures y n j|) / (2*(n:ℝ)) ≤ 1/(n:ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := div_le_div_of_nonneg_right (endpoint_l1_bound y n)
    (show 0 ≤ 2*(n:ℝ) from le_of_lt (mul_pos (by norm_num) hnR))
  have heq : (2:ℝ)/(2*(n:ℝ)) = 1/(n:ℝ) := by field_simp
  rwa [heq] at h

end PRNG.TransitionFlow
````
