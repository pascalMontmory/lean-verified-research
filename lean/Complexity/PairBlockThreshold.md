# Complexity/PairBlockThreshold — source et preuves en Markdown

[Source Lean](PairBlockThreshold.lean) · [Formules et portée](../../docs/complexity.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `0d9e39b31ed5713efb93aac984a6f0670805c74cccd40c246dd7240e4fc7122e`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PairBlockThreshold.abs_pair_local_le`
- `PairBlockThreshold.pair_local_cases`
- `PairBlockThreshold.prod_sub_pow_eq_centered_expansion`

## Portée enregistrée

Exact finite algebraic identities and obstructions to restricted polynomial identity testing schemes. No proof of P≠NP, VP≠VNP or general circuit lower bounds.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Algebraic checks for the disjoint-pair quadratic threshold argument.
Probability averaging and the binomial score estimate are stated in the
research report, not hidden as assumptions in these Lean lemmas.
-/

namespace PairBlockThreshold

def listProduct : List ℚ → ℚ
  | [] => 1
  | x :: xs => x * listProduct xs

def centeredProductExpansion : List ℚ → ℚ → ℚ
  | [], _ => 0
  | x :: xs, μ => (x - μ) * listProduct xs + μ * centeredProductExpansion xs μ

/-- Expanding a product around the product of its common block means. -/
theorem prod_sub_pow_eq_centered_expansion (xs : List ℚ) (μ : ℚ) :
    listProduct xs - μ ^ xs.length = centeredProductExpansion xs μ := by
  induction xs with
  | nil => simp [listProduct, centeredProductExpansion]
  | cons x xs ih =>
      simp only [listProduct, centeredProductExpansion, List.length_cons]
      rw [pow_succ]
      rw [← ih]
      ring

def pairLocalContribution (r t : ℕ) : ℚ :=
  (1 / 8) * (if r ≤ t then 1 else 0) +
  (1 / 4) * (if r ≤ t + 1 then 1 else 0) -
  (3 / 8) * (if r ≤ t + 2 then 1 else 0)

/-- The block contribution is zero away from the two threshold boundary
weights, and has the exact values `-3/8` and `-1/8` there. -/
theorem pair_local_cases (r t : ℕ) :
    pairLocalContribution r t =
      if r = t + 2 then -(3 / 8 : ℚ)
      else if r = t + 1 then -(1 / 8 : ℚ)
      else 0 := by
  unfold pairLocalContribution
  by_cases h0 : r ≤ t
  · have h01 : r ≤ t + 1 := Nat.le_trans h0 (Nat.le_succ t)
    have h02 : r ≤ t + 2 := Nat.le_trans h01 (Nat.le_succ (t + 1))
    have hnot : r ≠ t + 1 ∧ r ≠ t + 2 := by
      constructor
      · intro e
        subst r
        exact Nat.lt_irrefl t (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) h0)
      · intro e
        subst r
        exact Nat.lt_irrefl (t + 1)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self (t + 1))
            (Nat.le_trans h0 (Nat.le_succ t)))
    simp [h0, h01, h02, hnot.1, hnot.2]
    norm_num
  · by_cases h1 : r ≤ t + 1
    · have hlt : t < r := Nat.not_le.mp h0
      have hEq : r = t + 1 := Nat.le_antisymm h1 (Nat.succ_le_of_lt hlt)
      have h02 : r ≤ t + 2 := Nat.le_trans h1 (Nat.le_succ (t + 1))
      simp [h0, h1, h02, hEq]
      norm_num
    · by_cases h2 : r ≤ t + 2
      · have hlt : t + 1 < r := Nat.not_le.mp h1
        have hEq : r = t + 2 := Nat.le_antisymm h2 (Nat.succ_le_of_lt hlt)
        simp [h0, h1, h2, hEq]
      · have hgt : t + 2 < r := Nat.not_le.mp h2
        have hne1 : r ≠ t + 1 := by
          intro e
          subst r
          exact h1 le_rfl
        have hne2 : r ≠ t + 2 := by
          intro e
          subst r
          exact h2 le_rfl
        simp [h0, h1, h2, hne1, hne2]

theorem abs_pair_local_le (r t : ℕ) :
    |pairLocalContribution r t| ≤ (3 / 8 : ℚ) := by
  rw [pair_local_cases]
  split_ifs <;> norm_num [abs_of_nonneg, abs_of_nonpos]

#print axioms prod_sub_pow_eq_centered_expansion
#print axioms pair_local_cases
#print axioms abs_pair_local_le

end PairBlockThreshold
````
