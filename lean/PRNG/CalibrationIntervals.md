# PRNG/CalibrationIntervals — source et preuves en Markdown

[Source Lean](CalibrationIntervals.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `323f4b4f32ee511c47b904e300f7132eef579a4b6559df8d687cdbdedac921b1`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.CalibrationIntervals.clippedMass_identity`
- `PRNG.CalibrationIntervals.cumulative_partition`
- `PRNG.CalibrationIntervals.intervalCDF_bounds`
- `PRNG.CalibrationIntervals.randomized_pit_mixture`
- `PRNG.CalibrationIntervals.weighted_intervalCDF`

## Portée enregistrée

Finite partition-of-\[0,1\] CDF identity for randomized discrete PIT. The actual atom probabilities and conditional independent uniform randomization must be supplied; no PRNG independence theorem.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Exact interval identity underlying randomized discrete PIT (TACM 2.0 T12).
The theorem verifies the complete finite mixture CDF when atom probabilities
are the true null probabilities and auxiliary randomization is conditionally
uniform on each interval. It does not derive these hypotheses from a seed.
No Gaussian approximation is treated as an exact sampling law.
-/

open scoped BigOperators

namespace PRNG.CalibrationIntervals

noncomputable def clippedMass (a b z : ℝ) : ℝ := max 0 (min z b - a)

noncomputable def intervalCDF (a b z : ℝ) : ℝ := clippedMass a b z / (b-a)

theorem clippedMass_identity (a b z : ℝ) (hab : a ≤ b) :
    clippedMass a b z = min z b - min z a := by
  unfold clippedMass
  by_cases hza : z ≤ a
  · rw [min_eq_left (hza.trans hab), min_eq_left hza, max_eq_left (by linarith)]
    ring
  · have haz : a ≤ z := le_of_lt (lt_of_not_ge hza)
    rw [min_eq_right haz]
    exact max_eq_right (sub_nonneg.mpr (le_min haz hab))

theorem weighted_intervalCDF (a b z : ℝ) :
    (b-a) * intervalCDF a b z = clippedMass a b z := by
  unfold intervalCDF
  by_cases h : b-a = 0
  · have hba : b = a := by linarith
    subst b
    simp [clippedMass, max_eq_left (sub_nonpos.mpr (min_le_right z a))]
  · field_simp

theorem intervalCDF_bounds (a b z : ℝ) (hab : a < b) :
    0 ≤ intervalCDF a b z ∧ intervalCDF a b z ≤ 1 := by
  have hd : 0 < b-a := sub_pos.mpr hab
  constructor
  · exact div_nonneg (le_max_left _ _) hd.le
  · apply (div_le_one hd).mpr
    exact max_le hd.le (sub_le_sub_right (min_le_right z b) a)

theorem cumulative_partition (a : ℕ → ℝ) (ha : Monotone a) (n : ℕ) (z : ℝ) :
    (∑ i ∈ Finset.range n, clippedMass (a i) (a (i+1)) z) =
      min z (a n) - min z (a 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, clippedMass_identity _ _ _ (ha (Nat.le_succ n))]
    ring

/-- Normalized finite-atom mixture has the uniform CDF on [0,1]. -/
theorem randomized_pit_mixture (a : ℕ → ℝ) (ha : Monotone a)
    (n : ℕ) (h0 : a 0 = 0) (hn : a n = 1) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ i ∈ Finset.range n, (a (i+1)-a i) * intervalCDF (a i) (a (i+1)) z) = z := by
  have h : (∑ i ∈ Finset.range n, (a (i+1)-a i) * intervalCDF (a i) (a (i+1)) z) =
      ∑ i ∈ Finset.range n, clippedMass (a i) (a (i+1)) z := by
    apply Finset.sum_congr rfl
    intro i _
    exact weighted_intervalCDF _ _ _
  rw [h, cumulative_partition a ha, h0, hn, min_eq_left hz1, min_eq_right hz0, sub_zero]

end PRNG.CalibrationIntervals
````
