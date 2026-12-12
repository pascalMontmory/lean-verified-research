# Complexity/MedianAffineWalshQuota — source et preuves en Markdown

[Source Lean](MedianAffineWalshQuota.lean) · [Formules et portée](../../docs/complexity.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `8c1754c6fc34d669f26af0b4ee2f1e91ea3d65aad6f6ca46496c1632e95204eb`.
- Déclarations de ce fichier dans le catalogue : **13**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `MedianAffineWalshQuota.loss_le_gap`
- `MedianAffineWalshQuota.loss_le_one`
- `MedianAffineWalshQuota.loss_nonneg`
- `MedianAffineWalshQuota.oddDenom_ge_seven`
- `MedianAffineWalshQuota.oddDenom_pos`
- `MedianAffineWalshQuota.oddDenom_succ`
- `MedianAffineWalshQuota.partialLoss_lt_one_seventh`
- `MedianAffineWalshQuota.product_ge_one_sub_sum`
- `MedianAffineWalshQuota.product_le_one`
- `MedianAffineWalshQuota.product_nonneg`
- `MedianAffineWalshQuota.ratioLowerBound_gt_three_fifths`
- `MedianAffineWalshQuota.ratioLowerBound_lt_one`
- `MedianAffineWalshQuota.telescoping_sum`

## Portée enregistrée

Exact finite algebraic identities and obstructions to restricted polynomial identity testing schemes. No proof of P≠NP, VP≠VNP or general circuit lower bounds.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Exact rational estimate used in the median affine-Walsh obstruction.

The analytic Fourier identities and the binomial-ratio recurrence are stated
and proved in the accompanying report. This file formalizes the finite-product
bound from that recurrence; it does not formalize Reed--Muller codes or Walsh
transforms.
-/

namespace MedianAffineWalshQuota

open scoped BigOperators

def oddDenom (n : ℕ) : ℚ := ((4 * n + 3 : ℕ) : ℚ)

/-- The loss in the ratio recurrence at index `j`. -/
def loss (j : ℕ) : ℚ :=
  3 / (oddDenom j * (oddDenom j + 2))

/-- A telescoping upper bound for the recurrence loss. -/
def telescopingGap (j : ℕ) : ℚ :=
  1 / oddDenom j - 1 / oddDenom (j + 1)

lemma oddDenom_succ (n : ℕ) : oddDenom (n + 1) = oddDenom n + 4 := by
  simp [oddDenom]
  ring

lemma oddDenom_ge_seven (j : ℕ) : 7 ≤ oddDenom (j + 1) := by
  simp [oddDenom]
  push_cast
  nlinarith

lemma oddDenom_pos (n : ℕ) : 0 < oddDenom n := by
  unfold oddDenom
  positivity

lemma loss_nonneg (j : ℕ) : 0 ≤ loss j := by
  unfold loss
  have h2 : 0 ≤ oddDenom j + 2 := by linarith [oddDenom_pos j]
  exact div_nonneg (by norm_num) (mul_nonneg (le_of_lt (oddDenom_pos j))
    h2)

lemma loss_le_gap (j : ℕ) : loss (j + 1) ≤ telescopingGap (j + 1) := by
  let a := oddDenom (j + 1)
  have ha : 7 ≤ a := by
    dsimp [a]
    exact oddDenom_ge_seven j
  have ha_pos : 0 < a := by linarith
  have ha2_pos : 0 < a + 2 := by linarith
  have ha4_pos : 0 < a + 4 := by linarith
  have hnext : oddDenom (j + 2) = a + 4 := oddDenom_succ (j + 1)
  rw [telescopingGap, hnext]
  change 3 / (a * (a + 2)) ≤ 1 / a - 1 / (a + 4)
  have heq : 1 / a - 1 / (a + 4) = 4 / (a * (a + 4)) := by
    field_simp [ne_of_gt ha_pos, ne_of_gt ha4_pos]
  rw [heq]
  apply (div_le_div_iff (mul_pos ha_pos ha2_pos) (mul_pos ha_pos ha4_pos)).2
  nlinarith [ha]

def partialLossSum (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, loss (j + 1)

def partialCorrectionProduct (n : ℕ) : ℚ :=
  ∏ j ∈ Finset.range n, (1 - loss (j + 1))

lemma telescoping_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, telescopingGap (j + 1)) =
      1 / oddDenom 1 - 1 / oddDenom (n + 1) := by
  induction n with
  | zero => simp [telescopingGap]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [telescopingGap]
      ring

lemma partialLoss_lt_one_seventh (n : ℕ) : partialLossSum n < 1 / 7 := by
  calc
    partialLossSum n ≤
        ∑ j ∈ Finset.range n, telescopingGap (j + 1) := by
          unfold partialLossSum
          apply Finset.sum_le_sum
          intro j _hj
          exact loss_le_gap j
    _ = 1 / oddDenom 1 - 1 / oddDenom (n + 1) := telescoping_sum n
    _ < 1 / 7 := by
          have hden : 0 < oddDenom (n + 1) := oddDenom_pos (n + 1)
          have hpos : 0 < 1 / oddDenom (n + 1) := by positivity
          have hseven : oddDenom 1 = 7 := by norm_num [oddDenom]
          rw [hseven]
          linarith

lemma loss_le_one (j : ℕ) : loss (j + 1) ≤ 1 := by
  have hgap := loss_le_gap j
  have hfirst : 1 / oddDenom (j + 1) ≤ 1 / 7 := by
    have hden : 0 < oddDenom (j + 1) := oddDenom_pos (j + 1)
    apply (div_le_div_iff hden (by norm_num : (0 : ℚ) < 7)).2
    simpa using oddDenom_ge_seven j
  have hden2 : 0 < oddDenom (j + 2) := oddDenom_pos (j + 2)
  have hsecond : 0 < 1 / oddDenom (j + 2) := by positivity
  unfold telescopingGap at hgap
  have hbound : telescopingGap (j + 1) ≤ 1 / 7 := by
    change 1 / oddDenom (j + 1) - 1 / oddDenom (j + 2) ≤ 1 / 7
    linarith
  linarith [hgap, hbound]

lemma product_ge_one_sub_sum (n : ℕ) :
    1 - partialLossSum n ≤ partialCorrectionProduct n := by
  induction n with
  | zero => simp [partialLossSum, partialCorrectionProduct]
  | succ n ih =>
      simp only [partialLossSum, partialCorrectionProduct,
        Finset.sum_range_succ, Finset.prod_range_succ]
      have ha0 : 0 ≤ loss (n + 1) := loss_nonneg (n + 1)
      have ha1 : loss (n + 1) ≤ 1 := loss_le_one n
      have hs0 : 0 ≤ partialLossSum n := by
        unfold partialLossSum
        apply Finset.sum_nonneg
        intro j _hj
        exact loss_nonneg (j + 1)
      have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ha1)
      calc
        1 - (partialLossSum n + loss (n + 1)) ≤
            (1 - partialLossSum n) * (1 - loss (n + 1)) := by
              nlinarith [mul_nonneg hs0 ha0]
        _ ≤ partialCorrectionProduct n * (1 - loss (n + 1)) := hmul

/-- The central-binomial ratio recurrence starts at `4/5`; its remaining
finite product is uniformly greater than `6/7`. -/
def ratioLowerBound (q : ℕ) : ℚ :=
  (4 / 5) * partialCorrectionProduct (q - 1)

theorem ratioLowerBound_gt_three_fifths (q : ℕ) :
    3 / 5 < ratioLowerBound q := by
  have hsum := partialLoss_lt_one_seventh (q - 1)
  have hprod := product_ge_one_sub_sum (q - 1)
  have hprod' : 6 / 7 < partialCorrectionProduct (q - 1) := by
    linarith
  have hscale := mul_lt_mul_of_pos_left hprod' (by norm_num : (0 : ℚ) < 4 / 5)
  calc
    3 / 5 < (4 / 5) * (6 / 7) := by norm_num
    _ < (4 / 5) * partialCorrectionProduct (q - 1) := hscale
    _ = ratioLowerBound q := by rfl

lemma product_nonneg (n : ℕ) : 0 ≤ partialCorrectionProduct n := by
  unfold partialCorrectionProduct
  apply Finset.prod_nonneg
  intro j _hj
  exact sub_nonneg.mpr (loss_le_one j)

lemma product_le_one (n : ℕ) : partialCorrectionProduct n ≤ 1 := by
  induction n with
  | zero => simp [partialCorrectionProduct]
  | succ n ih =>
      simp only [partialCorrectionProduct, Finset.prod_range_succ]
      have hp0 : 0 ≤ partialCorrectionProduct n := product_nonneg n
      have hfactor : 1 - loss (n + 1) ≤ 1 := by linarith [loss_nonneg (n + 1)]
      have hmul := mul_le_mul_of_nonneg_left hfactor hp0
      calc
        partialCorrectionProduct n * (1 - loss (n + 1)) ≤
            partialCorrectionProduct n * 1 := hmul
        _ = partialCorrectionProduct n := by ring
        _ ≤ 1 := ih

/-- The recurrence ratio is strictly below one because every correction
factor is at most one. -/
theorem ratioLowerBound_lt_one (q : ℕ) : ratioLowerBound q < 1 := by
  have hprod := product_le_one (q - 1)
  have hscale := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℚ) ≤ 4 / 5)
  calc
    ratioLowerBound q ≤ 4 / 5 := by
      unfold ratioLowerBound
      simpa using hscale
    _ < 1 := by norm_num

#print axioms ratioLowerBound_gt_three_fifths
#print axioms ratioLowerBound_lt_one

end MedianAffineWalshQuota
````
