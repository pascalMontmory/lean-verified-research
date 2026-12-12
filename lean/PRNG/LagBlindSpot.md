# PRNG/LagBlindSpot — source et preuves en Markdown

[Source Lean](LagBlindSpot.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `9c589d0d81e7f6c81874711e5bc16df0d323226dd496bbf11deb9f4e8f90c8d9`.
- Déclarations de ce fichier dans le catalogue : **12**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `PRNG.LagBlindSpot.average_two_bits`
- `PRNG.LagBlindSpot.bit_parity`
- `PRNG.LagBlindSpot.every_odd_lag_pair_exact`
- `PRNG.LagBlindSpot.iid_variance_inflation`
- `PRNG.LagBlindSpot.lag_two_copy`
- `PRNG.LagBlindSpot.law_ext`
- `PRNG.LagBlindSpot.marginal_exact`
- `PRNG.LagBlindSpot.mean_exact`
- `PRNG.LagBlindSpot.mse_exact`
- `PRNG.LagBlindSpot.opposite_parity_pair_exact`
- `PRNG.LagBlindSpot.sum_even_horizon`
- `PRNG.LagBlindSpot.variance_exact`

## Portée enregistrée

Four equally likely two-bit seeds, repeated with period two. Exact uniform marginals and independent pair laws at every odd lag coexist with MSE and variance 1/8 for every positive even horizon. Lag two is a deterministic copy. This is a finite-law counterexample, not a measured defect in Montmory or Threefry.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.LawOperations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! A two-bit repeated stream: every opposite-parity pair has exactly the IID
Bernoulli law, but increasing the even horizon does not reduce mean-square error.
This concerns exact population pair laws, a stronger premise than passing a
finite-sample histogram test. It is not a new claim of probabilistic independence. -/
open scoped BigOperators
namespace PRNG.LagBlindSpot
open FiniteLaw

theorem law_ext {α : Type*} [Fintype α] (μ ν : Law α) (h : μ.mass = ν.mass) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

noncomputable def seedLaw : Law (Fin 4) where
  mass _ := 1/4
  nonneg _ := by norm_num
  total := by norm_num

noncomputable def fair : Law (Fin 2) where
  mass _ := 1/2
  nonneg _ := by norm_num
  total := by norm_num

def bit (s : Fin 4) (t : ℕ) : Fin 2 :=
  if t%2 = 0 then ⟨s.val%2, Nat.mod_lt _ (by decide)⟩
  else ⟨s.val/2, by omega⟩

noncomputable def output (s : Fin 4) (t : ℕ) : ℝ := (bit s t).val
noncomputable def average (m : ℕ) (s : Fin 4) : ℝ :=
  (∑ t ∈ Finset.range (2*m), output s t)/(2*m)

theorem bit_parity (s : Fin 4) (t : ℕ) : bit s t = bit s (t%2) := by
  simp [bit]

theorem marginal_exact (t : ℕ) : map seedLaw (fun s => bit s t) = fair := by
  apply law_ext
  funext b
  have ht : t%2 = 0 ∨ t%2 = 1 := by omega
  rcases ht with ht | ht <;> fin_cases b <;>
    norm_num [map, FiniteLaw.bind, point, seedLaw, fair, bit, ht, Fin.sum_univ_succ]

theorem opposite_parity_pair_exact (t u : ℕ) (h : t%2 ≠ u%2) :
    map seedLaw (fun s => (bit s t,bit s u)) = product fair fair := by
  apply law_ext
  funext b
  rcases b with ⟨b,c⟩
  have ht : t%2 = 0 ∨ t%2 = 1 := by omega
  have hu : u%2 = 0 ∨ u%2 = 1 := by omega
  rcases ht with ht | ht <;> rcases hu with hu | hu
  all_goals try omega
  all_goals fin_cases b <;> fin_cases c <;>
    norm_num [map, FiniteLaw.bind, point, seedLaw, product, fair, bit, ht, hu, Fin.sum_univ_succ]

theorem every_odd_lag_pair_exact (t lag : ℕ) (h : lag%2 = 1) :
    map seedLaw (fun s => (bit s t,bit s (t+lag))) = product fair fair := by
  apply opposite_parity_pair_exact
  omega

/-- Lag two detects the deterministic copy that all odd-lag pair laws miss. -/
theorem lag_two_copy (s : Fin 4) (t : ℕ) : bit s (t+2) = bit s t := by
  simp [bit, Nat.add_mod]

theorem sum_even_horizon (m : ℕ) (s : Fin 4) :
    (∑ t ∈ Finset.range (2*m), output s t) = (m:ℝ)*(output s 0+output s 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have he : output s (2*m) = output s 0 := by simp [output,bit]
    have ho : output s (2*m+1) = output s 1 := by simp [output,bit,Nat.add_mod]
    rw [he,ho]
    push_cast
    ring

theorem average_two_bits (m : ℕ) (hm : 0 < m) (s : Fin 4) :
    average m s = (output s 0+output s 1)/2 := by
  unfold average
  rw [sum_even_horizon]
  field_simp
  ring

theorem mean_exact (m : ℕ) (hm : 0 < m) : expectation seedLaw (average m) = 1/2 := by
  unfold expectation
  simp_rw [average_two_bits m hm]
  norm_num [expectation, seedLaw, output, bit, Fin.sum_univ_succ]

theorem mse_exact (m : ℕ) (hm : 0 < m) :
    expectation seedLaw (fun s => (average m s-1/2)^2) = 1/8 := by
  simp_rw [average_two_bits m hm]
  norm_num [expectation, seedLaw, output, bit, Fin.sum_univ_succ]

theorem variance_exact (m : ℕ) (hm : 0 < m) : variance seedLaw (average m) = 1/8 := by
  unfold variance
  rw [mean_exact m hm]
  exact mse_exact m hm

theorem iid_variance_inflation (m : ℕ) (hm : 0 < m) :
    variance seedLaw (average m) = (m:ℝ)*(1/(4*(2*m))) := by
  rw [variance_exact m hm]
  field_simp
  ring

end PRNG.LagBlindSpot
````
