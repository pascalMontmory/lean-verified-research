# Complexity/ThresholdAbelSummation — source et preuves en Markdown

[Source Lean](ThresholdAbelSummation.lean) · [Formules et portée](../../docs/complexity.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `f6f8be3d55dcc07fc4be276b43f4f5f98be615db2dc923b687e562e5b0f03df4`.
- Déclarations de ce fichier dans le catalogue : **4**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `ThresholdAbelSummation.abel_identity`
- `ThresholdAbelSummation.abs_weighted_sum_le_boundary`
- `ThresholdAbelSummation.prefixSum_succ`
- `ThresholdAbelSummation.sum_weight_differences`

## Portée enregistrée

Exact finite algebraic identities and obstructions to restricted polynomial identity testing schemes. No proof of P≠NP, VP≠VNP or general circuit lower bounds.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
An exact finite Abel-summation bound used for periodic signs against a
monotone binomial tail. The theorem is deliberately abstract: applications
must supply the interval-prefix bound and monotonicity of the weights.
-/

namespace ThresholdAbelSummation

open Finset BigOperators

def prefixSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k

theorem prefixSum_succ (a : ℕ → ℝ) (n : ℕ) :
    prefixSum a (n + 1) = prefixSum a n + a (n + 1) := by
  simp [prefixSum, Nat.add_assoc, Finset.sum_range_succ]

/-- Abel summation, with prefixes `sum_{k≤j} a k`. -/
theorem abel_identity (a w : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), a k * w k) =
      prefixSum a n * w n +
        ∑ j ∈ Finset.range n, prefixSum a j * (w j - w (j + 1)) := by
  induction n with
  | zero =>
      simp [prefixSum]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, prefixSum_succ, Finset.sum_range_succ]
      ring

theorem sum_weight_differences (w : ℕ → ℝ) (n : ℕ) :
    w n + ∑ j ∈ Finset.range n, (w j - w (j + 1)) = w 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith

/-- If every prefix of `a` is bounded by `M` and `w` is nonnegative and
nonincreasing, Abel summation bounds the weighted sum by its boundary weight. -/
theorem abs_weighted_sum_le_boundary
    (a w : ℕ → ℝ) (n : ℕ) (M : ℝ)
    (hw_nonneg : ∀ k ∈ Finset.range (n + 1), 0 ≤ w k)
    (hw_mono : ∀ k ∈ Finset.range n, w (k + 1) ≤ w k)
    (hprefix : ∀ j ∈ Finset.range (n + 1), |prefixSum a j| ≤ M) :
    |∑ k ∈ Finset.range (n + 1), a k * w k| ≤ M * w 0 := by
  have hdiff_nonneg : ∀ j ∈ Finset.range n, 0 ≤ w j - w (j + 1) := by
    intro j hj
    exact sub_nonneg.mpr (hw_mono j hj)
  rw [abel_identity]
  calc
    |prefixSum a n * w n +
        ∑ j ∈ Finset.range n, prefixSum a j * (w j - w (j + 1))|
        ≤ |prefixSum a n * w n| +
          |∑ j ∈ Finset.range n, prefixSum a j * (w j - w (j + 1))| :=
            abs_add _ _
    _ ≤ M * w n +
          ∑ j ∈ Finset.range n, M * (w j - w (j + 1)) := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (hw_nonneg n (by simp))]
        exact mul_le_mul_of_nonneg_right (hprefix n (by simp)) (hw_nonneg n (by simp))
      · calc
          |∑ j ∈ Finset.range n, prefixSum a j * (w j - w (j + 1))|
              ≤ ∑ j ∈ Finset.range n,
                  |prefixSum a j * (w j - w (j + 1))| :=
                    Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range n, M * (w j - w (j + 1)) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [abs_mul, abs_of_nonneg (hdiff_nonneg j hj)]
            exact mul_le_mul_of_nonneg_right
              (hprefix j (Finset.mem_range.mpr
                (lt_trans (Finset.mem_range.mp hj) (Nat.lt_succ_self n))))
              (hdiff_nonneg j hj)
    _ = M * (w n + ∑ j ∈ Finset.range n, (w j - w (j + 1))) := by
      rw [← Finset.mul_sum]
      ring
    _ = M * w 0 := by rw [sum_weight_differences]

#print axioms abel_identity
#print axioms abs_weighted_sum_le_boundary

end ThresholdAbelSummation
````
