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
