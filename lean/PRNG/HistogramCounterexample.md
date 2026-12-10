# PRNG/HistogramCounterexample — source et preuves en Markdown

[Source Lean](HistogramCounterexample.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `9e74895d4d900d90f3d12a14a06dc5c679155087d707209731a739b37ba7a7f3`.
- Déclarations de ce fichier dans le catalogue : **10**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.HistogramCounterexample.balanced_seed_chiSquare_zero`
- `PRNG.HistogramCounterexample.balanced_seed_counts`
- `PRNG.HistogramCounterexample.balanced_seed_positive_probability`
- `PRNG.HistogramCounterexample.balanced_transition_counts`
- `PRNG.HistogramCounterexample.balanced_transition_gap`
- `PRNG.HistogramCounterexample.balanced_transition_polynomial`
- `PRNG.HistogramCounterexample.balanced_transition_rows`
- `PRNG.HistogramCounterexample.estimates_exact`
- `PRNG.HistogramCounterexample.historical_variance_bound_false`
- `PRNG.HistogramCounterexample.seed_variance_exact`

## Portée enregistrée

Explicit three-seed law with estimator variance 1/24 and a positive-probability balanced histogram; exact transition counts/rows and polynomial giving gap 5/6. Refutes the historical universal chi-square/gap variance bound.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.FiniteLaw
import PRNG.ReplicatedEstimates
import PRNG.DiagnosticObstructions
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
An explicit finite-seed counterexample to the historical universal bound
Var(estimator) <= c chiSquare/(N gap). This new three-seed witness is smaller
than the historical eight-IID-bit witness; its law and every output are explicit.
It refutes a universal guarantee for PRNG seed laws, not a correctly qualified
stationary-chain covariance theorem.
-/

open scoped BigOperators

namespace PRNG.HistogramCounterexample

def streamBit (seed : Fin 3) (i : Fin 8) : ℕ :=
  if seed.val = 0 then 0 else if seed.val = 1 then 1 else
    DiagnosticObstructions.cycleBit i.val

noncomputable def estimate (seed : Fin 3) : ℝ :=
  ReplicatedEstimates.mean (fun i : Fin 8 => 1/4 + (streamBit seed i : ℝ)/2)

noncomputable def seedLaw : FiniteLaw.Law (Fin 3) where
  mass _ := 1/3
  nonneg _ := by norm_num
  total := by norm_num

def binCount (seed : Fin 3) (bit : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin 8 => streamBit seed i = bit).card

noncomputable def chiSquare (seed : Fin 3) : ℝ :=
  ((binCount seed 0 : ℝ)-4)^2/4 + ((binCount seed 1 : ℝ)-4)^2/4

theorem estimates_exact :
    estimate 0 = 1/4 ∧ estimate 1 = 3/4 ∧ estimate 2 = 1/2 := by
  norm_num [estimate, ReplicatedEstimates.mean, streamBit,
    DiagnosticObstructions.cycleBit, Fin.sum_univ_succ]

theorem balanced_seed_counts : binCount 2 0 = 4 ∧ binCount 2 1 = 4 := by decide

theorem balanced_seed_chiSquare_zero : chiSquare 2 = 0 := by
  simp only [chiSquare, balanced_seed_counts.1, balanced_seed_counts.2]
  norm_num

theorem seed_variance_exact : FiniteLaw.variance seedLaw estimate = 1/24 := by
  norm_num [FiniteLaw.variance, FiniteLaw.expectation, seedLaw,
    Fin.sum_univ_succ, estimates_exact.1, estimates_exact.2.1, estimates_exact.2.2]

theorem balanced_seed_positive_probability : seedLaw.mass 2 = 1/3 := rfl

def adjacentCount (i j : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin 7 =>
    streamBit 2 ⟨t.val, by omega⟩ = i ∧
    streamBit 2 ⟨t.val+1, by omega⟩ = j).card

theorem balanced_transition_counts :
    adjacentCount 0 0 = 2 ∧ adjacentCount 0 1 = 2 ∧
    adjacentCount 1 0 = 1 ∧ adjacentCount 1 1 = 2 := by decide

theorem balanced_transition_rows :
    (adjacentCount 0 0:ℝ)/(adjacentCount 0 0+adjacentCount 0 1) = 1/2 ∧
    (adjacentCount 0 1:ℝ)/(adjacentCount 0 0+adjacentCount 0 1) = 1/2 ∧
    (adjacentCount 1 0:ℝ)/(adjacentCount 1 0+adjacentCount 1 1) = 1/3 ∧
    (adjacentCount 1 1:ℝ)/(adjacentCount 1 0+adjacentCount 1 1) = 2/3 := by
  norm_num [balanced_transition_counts.1, balanced_transition_counts.2.1,
    balanced_transition_counts.2.2.1, balanced_transition_counts.2.2.2]

/-- Characteristic polynomial of the empirical two-bin matrix for 00110011. -/
theorem balanced_transition_polynomial (z : ℝ) :
    (1/2-z)*(2/3-z) - (1/2)*(1/3) = (z-1)*(z-1/6) := by ring

theorem balanced_transition_gap : 1 - |(1/6 : ℝ)| = 5/6 := by
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/6)]
  norm_num

theorem historical_variance_bound_false (c : ℝ) :
    ¬ FiniteLaw.variance seedLaw estimate ≤ c / 8 * (chiSquare 2 / (5/6)) := by
  rw [seed_variance_exact, balanced_seed_chiSquare_zero]
  norm_num

end PRNG.HistogramCounterexample
````
