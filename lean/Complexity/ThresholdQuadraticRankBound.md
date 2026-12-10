# Complexity/ThresholdQuadraticRankBound — source et preuves en Markdown

[Source Lean](ThresholdQuadraticRankBound.lean) · [Formules et portée](../../docs/complexity.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `1b33783de76ac495bd4a045b0a877c42f05bced32c63f88b27d780eba146e871`.
- Déclarations de ce fichier dans le catalogue : **2**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `ThresholdQuadraticRankBound.bit_covariance_bound`
- `ThresholdQuadraticRankBound.flat_spectrum_sum_bound`

## Portée enregistrée

Exact finite algebraic identities and obstructions to restricted polynomial identity testing schemes. No proof of P≠NP, VP≠VNP or general circuit lower bounds.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The finite Fourier aggregation step in the fixed-polar-rank threshold bound.

The analytic inputs are deliberately explicit: a quadratic phase of polar
rank `2*a` has at most `2^(2*a)` supported coefficients, each of magnitude
`2^(-a)`; every nonconstant threshold coefficient has magnitude at most
`b/2`. This file proves only the resulting finite-sum estimate. It does not
formalize the Walsh/Gauss-sum theorem, the binomial score inequality, or the
Reed–Muller distance bound.
-/

namespace ThresholdQuadraticRankBound

open Finset BigOperators

/-- Flat spectral support times a uniform coefficient bound. -/
theorem flat_spectrum_sum_bound {α : Type*} [DecidableEq α]
    (support : Finset α) (a : ℕ) (b : ℝ)
    (f g : α → ℝ)
    (hb : 0 ≤ b)
    (hcard : support.card ≤ 2 ^ (2 * a))
    (hf : ∀ x ∈ support, |f x| ≤ b / 2)
    (hg : ∀ x ∈ support, |g x| = 1 / (2 : ℝ) ^ a) :
    |∑ x ∈ support, f x * g x| ≤ (2 : ℝ) ^ a * b / 2 := by
  calc
    |∑ x ∈ support, f x * g x|
        ≤ ∑ x ∈ support, |f x * g x| := by
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ support, ((b / 2) * (1 / (2 : ℝ) ^ a)) := by
          apply Finset.sum_le_sum
          intro x hx
          rw [abs_mul, hg x hx]
          exact mul_le_mul_of_nonneg_right (hf x hx) (by positivity)
    _ = (support.card : ℝ) * ((b / 2) * (1 / (2 : ℝ) ^ a)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ (2 * a) : ℝ) * ((b / 2) * (1 / (2 : ℝ) ^ a)) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast hcard
          · positivity
    _ = (2 : ℝ) ^ a * b / 2 := by
          norm_cast
          rw [Nat.mul_comm 2 a, pow_mul]
          field_simp
          ring

/-- Converting the sign phase to the `{0,1}` output contributes the exact
factor `1/2` in the covariance. -/
theorem bit_covariance_bound {α : Type*} [DecidableEq α]
    (support : Finset α) (a : ℕ) (b : ℝ)
    (f g : α → ℝ)
    (hb : 0 ≤ b)
    (hcard : support.card ≤ 2 ^ (2 * a))
    (hf : ∀ x ∈ support, |f x| ≤ b / 2)
    (hg : ∀ x ∈ support, |g x| = 1 / (2 : ℝ) ^ a) :
    |-(1 / 2 : ℝ) * ∑ x ∈ support, f x * g x|
      ≤ (2 : ℝ) ^ a * b / 4 := by
  have hsum := flat_spectrum_sum_bound support a b f g hb hcard hf hg
  rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  calc
    (1 / 2 : ℝ) * |∑ x ∈ support, f x * g x|
        ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ a * b / 2) := by
          exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (2 : ℝ) ^ a * b / 4 := by ring

end ThresholdQuadraticRankBound

#print axioms ThresholdQuadraticRankBound.flat_spectrum_sum_bound
#print axioms ThresholdQuadraticRankBound.bit_covariance_bound
````
