# PRNG/ReplicatedEstimates — source et preuves en Markdown

[Source Lean](ReplicatedEstimates.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `a898bcc24fb2aadbc96e4f9a601a8a9d8cb59ff78dc38306f8e10e0c7e155658`.
- Déclarations de ce fichier dans le catalogue : **10**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.ReplicatedEstimates.centered_sum_zero`
- `PRNG.ReplicatedEstimates.constant_mse`
- `PRNG.ReplicatedEstimates.constant_variance_zero`
- `PRNG.ReplicatedEstimates.mean_affine`
- `PRNG.ReplicatedEstimates.mse_variance_bias`
- `PRNG.ReplicatedEstimates.sampleVariance_affine`
- `PRNG.ReplicatedEstimates.sampleVariance_nonneg`
- `PRNG.ReplicatedEstimates.sampleVariance_shift`
- `PRNG.ReplicatedEstimates.squared_error_decomposition`
- `PRNG.ReplicatedEstimates.zero_variance_positive_mse`

## Portée enregistrée

Exact descriptive mean, sample-variance and MSE formulas, affine transformation and bias invisible to variance. Replicates need not be Gaussian or independent for these identities.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Exact descriptive identities for TACM replicated estimates (TACM 2.0, T11/T12).
The entries are the replicate estimates, not the raw draws of one replicate.
No independence, Gaussian law or PRNG quality is inferred from these identities.
-/

open scoped BigOperators

namespace PRNG.ReplicatedEstimates

noncomputable def mean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

noncomputable def sampleVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, (x i - mean x) ^ 2) / ((n : ℝ) - 1)

noncomputable def mse {n : ℕ} (x : Fin n → ℝ) (target : ℝ) : ℝ :=
  (∑ i, (x i - target) ^ 2) / n

theorem mean_affine {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (a b : ℝ) :
    mean (fun i => a * x i + b) = a * mean x + b := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [mean, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem centered_sum_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i, (x i - mean x) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mean]
  field_simp

theorem sampleVariance_nonneg {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) :
    0 ≤ sampleVariance x := by
  have h : (0 : ℝ) < n - 1 := by
    have h' : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) h.le

theorem sampleVariance_affine {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (a b : ℝ) :
    sampleVariance (fun i => a * x i + b) = a ^ 2 * sampleVariance x := by
  unfold sampleVariance
  rw [mean_affine hn]
  have h : (∑ i, (a * x i + b - (a * mean x + b)) ^ 2) =
      a ^ 2 * ∑ i, (x i - mean x) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  ring

theorem sampleVariance_shift {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (b : ℝ) :
    sampleVariance (fun i => x i + b) = sampleVariance x := by
  simpa using sampleVariance_affine hn x 1 b

theorem squared_error_decomposition {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (target : ℝ) :
    (∑ i, (x i - target) ^ 2) =
      (∑ i, (x i - mean x) ^ 2) + n * (mean x - target) ^ 2 := by
  calc
    (∑ i, (x i - target) ^ 2) = ∑ i,
        ((x i - mean x)^2 + 2 * (mean x - target) * (x i - mean x) +
          (mean x - target)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
        centered_sum_zero hn, mul_zero, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem mse_variance_bias {n : ℕ} (hn : 1 < n)
    (x : Fin n → ℝ) (target : ℝ) :
    mse x target = ((n : ℝ) - 1) / n * sampleVariance x + (mean x - target)^2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn))
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  unfold mse sampleVariance
  rw [squared_error_decomposition (lt_trans Nat.zero_lt_one hn)]
  field_simp
  ring

theorem constant_variance_zero {n : ℕ} (hn : 0 < n) (c : ℝ) :
    sampleVariance (fun _ : Fin n => c) = 0 := by
  have h := sampleVariance_affine hn (fun _ : Fin n => (0 : ℝ)) 0 c
  simpa using h

theorem constant_mse {n : ℕ} (hn : 0 < n) (c target : ℝ) :
    mse (fun _ : Fin n => c) target = (c - target)^2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [mse, hn0]

/-- Zero replicate variance is compatible with arbitrary nonzero squared bias. -/
theorem zero_variance_positive_mse {n : ℕ} (hn : 0 < n) (c target : ℝ)
    (hc : c ≠ target) :
    sampleVariance (fun _ : Fin n => c) = 0 ∧
      0 < mse (fun _ : Fin n => c) target := by
  constructor
  · exact constant_variance_zero hn c
  · rw [constant_mse hn]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hc)

end PRNG.ReplicatedEstimates
````
