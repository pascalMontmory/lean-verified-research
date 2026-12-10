# PRNG/OverlapCovariance — source et preuves en Markdown

[Source Lean](OverlapCovariance.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `bf29d522220301238bffed547ccb1062c47593e1df4937a6d1af981f5d93ecda`.
- Déclarations de ce fichier dans le catalogue : **4**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.OverlapCovariance.antisymmetric_eigen_zero`
- `PRNG.OverlapCovariance.constant_eigen_zero`
- `PRNG.OverlapCovariance.doubly_centered_eigen_one`
- `PRNG.OverlapCovariance.symmetric_eigen_two`

## Portée enregistrée

Four invariant-subspace identities for the written overlapping-pair covariance operator. The covariance derivation, eigenspace dimensions/completeness and limiting distribution are not formalized.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.FiniteLaw
import Mathlib.Tactic.FieldSimp

/-! TACM 2.0 T10: algebra of the limiting covariance operator for overlapping
pairs. These identities alone do not prove the CLT, dimensions, completeness
of the eigenspaces, or the claimed chi-square mixture distribution. -/
open scoped BigOperators
namespace PRNG.OverlapCovariance

noncomputable def row {q : ℕ} (v : Fin q → Fin q → ℝ) (i : Fin q) := ∑ j, v i j
noncomputable def col {q : ℕ} (v : Fin q → Fin q → ℝ) (j : Fin q) := ∑ i, v i j
noncomputable def total {q : ℕ} (v : Fin q → Fin q → ℝ) := ∑ i, ∑ j, v i j
noncomputable def covarianceOperator {q : ℕ} (v : Fin q → Fin q → ℝ)
    (i j : Fin q) := v i j + (row v j+col v i)/q - 3*total v/q^2

theorem constant_eigen_zero {q : ℕ} (hq : 0 < q) (c : ℝ) (i j : Fin q) :
    covarianceOperator (fun _ _ : Fin q => c) i j = 0 := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  simp only [covarianceOperator, row, col, total, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem antisymmetric_eigen_zero {q : ℕ} (hq : 0 < q)
    (a : Fin q → ℝ) (ha : ∑ i, a i = 0) (i j : Fin q) :
    covarianceOperator (fun i j => a i-a j) i j = 0 := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  simp only [covarianceOperator, row, col, total, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ha, mul_zero, sub_zero, zero_sub]
  field_simp
  ring

theorem symmetric_eigen_two {q : ℕ} (hq : 0 < q)
    (a : Fin q → ℝ) (ha : ∑ i, a i = 0) (i j : Fin q) :
    covarianceOperator (fun i j => a i+a j) i j = 2*(a i+a j) := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  simp only [covarianceOperator, row, col, total, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ha, mul_zero, add_zero, zero_add]
  field_simp
  ring

theorem doubly_centered_eigen_one {q : ℕ} (v : Fin q → Fin q → ℝ)
    (hr : ∀ i, row v i = 0) (hc : ∀ j, col v j = 0) (i j : Fin q) :
    covarianceOperator v i j = v i j := by
  have ht : total v = 0 := by change (∑ i, row v i) = 0; simp [hr]
  simp [covarianceOperator, hr, hc, ht]

end PRNG.OverlapCovariance
````
