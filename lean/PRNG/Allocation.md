# PRNG/Allocation — source et preuves en Markdown

[Source Lean](Allocation.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `bc7d7195ea44d295008242a21cf655ceeb2bd5fcdf230e20d5b040676cccbde2`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `PRNG.Allocation.allocation_budget_bound`
- `PRNG.Allocation.allocation_minimum_bound`
- `PRNG.Allocation.allocation_square_certificate`
- `PRNG.Allocation.optimal_budget`
- `PRNG.Allocation.optimal_objective`

## Portée enregistrée

Continuous positive allocation: square certificate, global lower bound, attained budget and objective. The variance objective, independence and unbiasedness are not inferred from diagnostic scores.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
TACM 2.0 T18: continuous allocation of a declared variance budget.
q_i represents |w_i| sigma_i, r_i the positive square root of unit cost.
The objective sum q_i^2/N_i is assumed to be the correct variance objective;
this file does not infer unbiasedness or independence of the estimators.
-/

open scoped BigOperators

namespace PRNG.Allocation

theorem allocation_square_certificate (q r N k : ℝ) (hN : 0 < N) :
    2*k*q*r ≤ q^2/N + k^2*r^2*N := by
  have h := div_nonneg (sq_nonneg (q-k*r*N)) hN.le
  have heq : (q-k*r*N)^2/N = q^2/N + k^2*r^2*N - 2*k*q*r := by
    field_simp
    ring
  rw [heq] at h
  linarith

theorem allocation_budget_bound {ι : Type*} [Fintype ι]
    (q r N : ι → ℝ) (hN : ∀ i, 0 < N i) (T k : ℝ)
    (hbudget : ∑ i, (r i)^2 * N i = T) :
    2*k*(∑ i, q i * r i) - k^2*T ≤ ∑ i, (q i)^2 / N i := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => allocation_square_certificate (q i) (r i) (N i) k (hN i))
  have hleft : (∑ i, 2*k*q i*r i) = 2*k*(∑ i, q i*r i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright : (∑ i, ((q i)^2/N i + k^2*(r i)^2*N i)) =
      (∑ i, (q i)^2/N i) + k^2*T := by
    rw [Finset.sum_add_distrib, ← hbudget, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hleft, hright] at h
  linarith

theorem allocation_minimum_bound {ι : Type*} [Fintype ι]
    (q r N : ι → ℝ) (hN : ∀ i, 0 < N i) (T : ℝ) (hT : 0 < T)
    (hbudget : ∑ i, (r i)^2 * N i = T) :
    (∑ i, q i*r i)^2 / T ≤ ∑ i, (q i)^2 / N i := by
  have h := allocation_budget_bound q r N hN T ((∑ i, q i*r i)/T) hbudget
  have heq : 2*((∑ i, q i*r i)/T)*(∑ i, q i*r i) -
      ((∑ i, q i*r i)/T)^2*T = (∑ i, q i*r i)^2/T := by
    field_simp
    ring
  rwa [heq] at h

noncomputable def optimal {ι : Type*} [Fintype ι]
    (q r : ι → ℝ) (T : ℝ) (i : ι) := T*q i/(r i*(∑ j, q j*r j))

theorem optimal_budget {ι : Type*} [Fintype ι]
    (q r : ι → ℝ) (T : ℝ) (hr : ∀ i, r i ≠ 0)
    (hS : (∑ i, q i*r i) ≠ 0) :
    (∑ i, (r i)^2 * optimal q r T i) = T := by
  have h : (∑ i, (r i)^2 * optimal q r T i) =
      T/(∑ i, q i*r i) * (∑ i, q i*r i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold optimal
    field_simp [hr i]
    ring
  rw [h, div_mul_cancel₀ _ hS]

theorem optimal_objective {ι : Type*} [Fintype ι]
    (q r : ι → ℝ) (T : ℝ) (hq : ∀ i, q i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (hT : T ≠ 0) :
    (∑ i, (q i)^2 / optimal q r T i) = (∑ i, q i*r i)^2/T := by
  calc
    _ = (∑ i, q i*r i)/T * (∑ i, q i*r i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold optimal
      field_simp [hq i, hr i]
      ring
    _ = _ := by ring

end PRNG.Allocation
````
