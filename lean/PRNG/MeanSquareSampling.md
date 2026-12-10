# PRNG/MeanSquareSampling — source et preuves en Markdown

[Source Lean](MeanSquareSampling.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `c97b638e423309b5088cd69932bd7fd73df8e46bd2d185935eba8308fce57ca1`.
- Déclarations de ce fichier dans le catalogue : **7**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.MeanSquareSampling.average_error`
- `PRNG.MeanSquareSampling.average_preserves_mean`
- `PRNG.MeanSquareSampling.mse_covariance_allowance`
- `PRNG.MeanSquareSampling.mse_double_sum`
- `PRNG.MeanSquareSampling.mse_row_bound`
- `PRNG.MeanSquareSampling.mse_uncorrelated_bound`
- `PRNG.MeanSquareSampling.robust_control_average`

## Portée enregistrée

Exact finite joint-law MSE of an average, complete cross-moment row bounds, the uncorrelated special case, and the connection to conservative control corrections. No independence or covariance estimate is inferred from diagnostic scores.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.CertifiedControl

/-! Finite-sample mean-square error from the actual joint law. A row bound on
cross moments replaces any implicit independence assumption. -/
open scoped BigOperators
namespace PRNG.MeanSquareSampling
open FiniteLaw CertifiedControl

noncomputable def average {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) (s : Ω) : ℝ :=
  (∑ i, X i s) / n

theorem average_error {Ω : Type*} (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (target : ℝ) (s : Ω) :
    average n X s - target = (∑ i, (X i s - target)) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  simp only [average, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem average_preserves_mean {Ω : Type*} [Fintype Ω]
    (μ : Law Ω) (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ) (target : ℝ)
    (hmean : ∀ i, expectation μ (X i) = target) :
    expectation μ (average n X) = target := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  unfold average
  simp only [div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹,
    expectation_smul, expectation_sum, hmean]
  simp [hn0]

theorem mse_double_sum {Ω : Type*} [Fintype Ω]
    (μ : Law Ω) (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ) (target : ℝ) :
    mse μ (average n X) target =
      (∑ i, ∑ j, expectation μ (fun s => (X i s-target)*(X j s-target))) / (n:ℝ)^2 := by
  have he : (fun s => (average n X s-target)^2) =
      (fun s => (1/(n:ℝ)^2) * ∑ i, ∑ j, (X i s-target)*(X j s-target)) := by
    funext s
    rw [average_error n hn]
    simp only [← Finset.sum_mul_sum]
    ring
  unfold mse
  rw [he, expectation_smul, expectation_sum]
  simp only [expectation_sum]
  ring

/-- A bound for the complete cross-moment row, not a few observed lags. -/
theorem mse_row_bound {Ω : Type*} [Fintype Ω]
    (μ : Law Ω) (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ) (target A : ℝ)
    (hrow : ∀ i, (∑ j, expectation μ (fun s => (X i s-target)*(X j s-target))) ≤ A) :
    mse μ (average n X) target ≤ A/n := by
  rw [mse_double_sum μ n hn]
  calc
    _ ≤ (∑ _i : Fin n, A)/(n:ℝ)^2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hrow i) (sq_nonneg _)
    _ = A/n := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring

/-- Vanishing off-diagonal cross moments and a diagonal MSE bound suffice.
For unbiased observations these off-diagonal moments are covariances. -/
theorem mse_uncorrelated_bound {Ω : Type*} [Fintype Ω]
    (μ : Law Ω) (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ) (target V : ℝ)
    (hdiag : ∀ i, mse μ (X i) target ≤ V)
    (hoff : ∀ i j, i ≠ j → expectation μ (fun s => (X i s-target)*(X j s-target)) = 0) :
    mse μ (average n X) target ≤ V/n := by
  apply mse_row_bound μ n hn X target V
  intro i
  have he : (∑ j, expectation μ (fun s => (X i s-target)*(X j s-target))) =
      mse μ (X i) target := by
    rw [Finset.sum_eq_single i]
    · simp [mse, pow_two]
    · intro j _ hji
      exact hoff i j (Ne.symm hji)
    · simp
  rw [he]
  exact hdiag i

theorem mse_covariance_allowance {Ω : Type*} [Fintype Ω]
    (μ : Law Ω) (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ) (target V C : ℝ)
    (hdiag : ∀ i, mse μ (X i) target ≤ V)
    (hoff : ∀ i, (∑ j ∈ Finset.univ.erase i,
      expectation μ (fun s => (X i s-target)*(X j s-target))) ≤ C) :
    mse μ (average n X) target ≤ (V+C)/n := by
  apply mse_row_bound μ n hn X target (V+C)
  intro i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hd : expectation μ (fun s => (X i s-target)*(X i s-target)) ≤ V := by
    simpa only [mse,pow_two] using hdiag i
  linarith [hoff i]

/-- Connect the existing conservative control certificate to the full average.
The off-diagonal allowance concerns the corrected observations. -/
theorem robust_control_average {Ω : Type*} [Fintype Ω]
    (μ : Law Ω) (n : ℕ) (hn : 0 < n) (f z : Fin n → Ω → ℝ)
    (target V lo up C : ℝ) (hl : 0 ≤ lo) (hu : 0 < up)
    (hbase : ∀ i, mse μ (f i) target ≤ V)
    (hcross : ∀ i, lo ≤ expectation μ (fun s => (f i s-target)*z i s))
    (hcontrol : ∀ i, expectation μ (fun s => (z i s)^2) ≤ up)
    (hoff : ∀ i, (∑ j ∈ Finset.univ.erase i,
      expectation μ (fun s => (corrected (f i) (z i) (lo/up) s-target)*
        (corrected (f j) (z j) (lo/up) s-target))) ≤ C) :
    mse μ (average n (fun i => corrected (f i) (z i) (lo/up))) target ≤
      (V-lo^2/up+C)/n := by
  apply mse_covariance_allowance μ n hn _ target (V-lo^2/up) C _ hoff
  intro i
  have h := robust_gain μ (f i) (z i) target lo up hl hu (hcross i) (hcontrol i)
  linarith [hbase i]

end PRNG.MeanSquareSampling
````
