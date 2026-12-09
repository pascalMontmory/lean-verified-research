# PRNG/CertifiedControl — source et preuves en Markdown

[Source Lean](CertifiedControl.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `e03919ab7260398f409cf7d6e309f3483af239054b16069cb9e6a73ad2c53fb9`.
- Déclarations de ce fichier dans le catalogue : **15**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `PRNG.CertifiedControl.centered_mse`
- `PRNG.CertifiedControl.centering_error`
- `PRNG.CertifiedControl.centering_error_bound`
- `PRNG.CertifiedControl.cross_moment_target_independent`
- `PRNG.CertifiedControl.expectation_corrected`
- `PRNG.CertifiedControl.mse_expansion`
- `PRNG.CertifiedControl.preserves_mean`
- `PRNG.CertifiedControl.robust_gain`
- `PRNG.CertifiedControl.robust_quadratic_bound`
- `PRNG.CertifiedControl.robust_variance_gain`
- `PRNG.CertifiedControl.robust_weight_minimizes`
- `PRNG.CertifiedControl.robust_weight_optimal`
- `PRNG.CertifiedControl.rounded_weight_gain`
- `PRNG.CertifiedControl.safe_weight_nonincrease`
- `PRNG.CertifiedControl.work_normalized_improvement`

## Portée enregistrée

Finite-law control corrections preserve the mean when the control has exact mean zero. MSE expansion, conservative moment certificate, optimal coefficient for its quadratic upper bound, rounding tolerance, fallback to zero and a work-normalized variance criterion. Moment bounds and coefficient-error bounds are explicit hypotheses, not empirical estimates.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.LawOperations
import Mathlib.Tactic.FieldSimp

/-! Control-variate certificates on an explicit finite law. The law and the
raw draws are unchanged. Bounds on moments are hypotheses, never inferred
from an empirical fit. -/
open scoped BigOperators
namespace PRNG.CertifiedControl
open FiniteLaw

noncomputable def corrected {α : Type*} (f z : α → ℝ) (b : ℝ) : α → ℝ :=
  fun s => f s-b*z s

noncomputable def mse {α : Type*} [Fintype α] (μ : Law α)
    (f : α → ℝ) (target : ℝ) := expectation μ (fun s => (f s-target)^2)

theorem expectation_corrected {α : Type*} [Fintype α] (μ : Law α)
    (f z : α → ℝ) (b : ℝ) :
    expectation μ (corrected f z b) = expectation μ f-b*expectation μ z := by
  simp [corrected,expectation,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm]

theorem preserves_mean {α : Type*} [Fintype α] (μ : Law α)
    (f z : α → ℝ) (b : ℝ) (hz : expectation μ z = 0) :
    expectation μ (corrected f z b) = expectation μ f := by
  rw [expectation_corrected,hz,mul_zero,sub_zero]

theorem mse_expansion {α : Type*} [Fintype α] (μ : Law α)
    (f z : α → ℝ) (target b : ℝ) :
    mse μ (corrected f z b) target = mse μ f target -
      2*b*expectation μ (fun s => (f s-target)*z s) +
      b^2*expectation μ (fun s => (z s)^2) := by
  unfold mse corrected expectation
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem cross_moment_target_independent {α : Type*} [Fintype α]
    (μ : Law α) (f z : α → ℝ) (target : ℝ) (hz : expectation μ z = 0) :
    expectation μ (fun s => (f s-target)*z s) = expectation μ (fun s => f s*z s) := by
  have h : expectation μ (fun s => (f s-target)*z s) =
      expectation μ (fun s => f s*z s)-target*expectation μ z := by
    simp [expectation,sub_mul,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm,mul_assoc]
  rw [h,hz,mul_zero,sub_zero]

theorem centered_mse {α : Type*} [Fintype α] (μ : Law α) (f : α → ℝ) :
    mse μ f (expectation μ f) = variance μ f := rfl

theorem robust_quadratic_bound (C V lo up b : ℝ)
    (hC : lo ≤ C) (hV : V ≤ up) (hb : 0 ≤ b) :
    -2*b*C+b^2*V ≤ -2*b*lo+b^2*up := by
  have hc := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 2*b)
  have hv := mul_le_mul_of_nonneg_left hV (sq_nonneg b)
  linarith

theorem robust_weight_optimal (lo up b : ℝ) (hu : 0 < up) :
    -2*b*lo+b^2*up = -lo^2/up+up*(b-lo/up)^2 := by
  field_simp
  ring

theorem robust_weight_minimizes (lo up b : ℝ) (hu : 0 < up) :
    -lo^2/up ≤ -2*b*lo+b^2*up := by
  rw [robust_weight_optimal lo up b hu]
  nlinarith [mul_nonneg (le_of_lt hu) (sq_nonneg (b-lo/up))]

theorem robust_gain {α : Type*} [Fintype α] (μ : Law α)
    (f z : α → ℝ) (target lo up : ℝ)
    (hl : 0 ≤ lo) (hu : 0 < up)
    (hC : lo ≤ expectation μ (fun s => (f s-target)*z s))
    (hV : expectation μ (fun s => (z s)^2) ≤ up) :
    mse μ (corrected f z (lo/up)) target ≤ mse μ f target-lo^2/up := by
  rw [mse_expansion]
  have h := robust_quadratic_bound _ _ lo up (lo/up) hC hV (div_nonneg hl hu.le)
  have he : -2*(lo/up)*lo+(lo/up)^2*up = -lo^2/up := by field_simp; ring
  rw [he] at h
  convert add_le_add_left h (mse μ f target) using 1 <;> ring

theorem robust_variance_gain {α : Type*} [Fintype α] (μ : Law α)
    (f z : α → ℝ) (lo up : ℝ) (hz : expectation μ z = 0)
    (hl : 0 ≤ lo) (hu : 0 < up)
    (hC : lo ≤ expectation μ (fun s => f s*z s))
    (hV : expectation μ (fun s => (z s)^2) ≤ up) :
    variance μ (corrected f z (lo/up)) ≤ variance μ f-lo^2/up := by
  have h := robust_gain μ f z (expectation μ f) lo up hl hu
    (by simpa only [cross_moment_target_independent μ f z _ hz] using hC) hV
  unfold variance
  rw [preserves_mean μ f z _ hz]
  exact h

theorem centering_error {α : Type*} [Fintype α] (μ : Law α)
    (f g : α → ℝ) (c b : ℝ) :
    expectation μ (corrected f (fun s => g s-c) b)-expectation μ f =
      b*(c-expectation μ g) := by
  rw [expectation_corrected]
  have h : expectation μ (fun s => g s-c) = expectation μ g-c := by
    simp [expectation,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,μ.total]
  rw [h]
  ring

theorem centering_error_bound {α : Type*} [Fintype α] (μ : Law α)
    (f g : α → ℝ) (c b delta : ℝ) (h : |c-expectation μ g| ≤ delta) :
    |expectation μ (corrected f (fun s => g s-c) b)-expectation μ f| ≤ |b| * delta := by
  rw [centering_error,abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg b)

/-- A certificate can absorb fixed-coefficient implementation error. -/
theorem rounded_weight_gain {α : Type*} [Fintype α] (μ : Law α)
    (f z : α → ℝ) (target lo up b epsilon : ℝ)
    (hu : 0 < up) (hb : 0 ≤ b) (he : |b-lo/up| ≤ epsilon)
    (hC : lo ≤ expectation μ (fun s => (f s-target)*z s))
    (hV : expectation μ (fun s => (z s)^2) ≤ up) :
    mse μ (corrected f z b) target ≤ mse μ f target-lo^2/up+up*epsilon^2 := by
  rw [mse_expansion]
  have h := robust_quadratic_bound _ _ lo up b hC hV hb
  rw [robust_weight_optimal lo up b hu] at h
  have he0 : 0 ≤ epsilon := le_trans (abs_nonneg _) he
  have hs : (b-lo/up)^2 ≤ epsilon^2 := by nlinarith [sq_abs (b-lo/up),abs_nonneg (b-lo/up)]
  have hm := mul_le_mul_of_nonneg_left hs hu.le
  have ht := le_trans h (add_le_add_left hm (-lo^2/up))
  convert add_le_add_left ht (mse μ f target) using 1 <;> ring

noncomputable def safeWeight (lo up : ℝ) : ℝ :=
  if 0 < lo ∧ 0 < up then lo/up else 0

theorem safe_weight_nonincrease {α : Type*} [Fintype α] (μ : Law α)
    (f z : α → ℝ) (target lo up : ℝ)
    (hC : lo ≤ expectation μ (fun s => (f s-target)*z s))
    (hV : expectation μ (fun s => (z s)^2) ≤ up) :
    mse μ (corrected f z (safeWeight lo up)) target ≤ mse μ f target := by
  unfold safeWeight
  split_ifs with h
  · have hg := robust_gain μ f z target lo up h.1.le h.2 hC hV
    have hp : 0 ≤ lo^2/up := div_nonneg (sq_nonneg lo) h.2.le
    linarith
  · rw [show corrected f z 0 = f by funext s; simp [corrected]]

/-- A variance reduction must also pay for the added deterministic cost to
improve this work-normalized variance metric. No runtime is measured here. -/
theorem work_normalized_improvement (oldVar newVar gain cost overhead : ℝ)
    (hc : 0 < cost) (ho : 0 ≤ overhead)
    (hv : newVar ≤ oldVar-gain)
    (hg : oldVar*overhead < gain*(cost+overhead)) :
    newVar*(cost+overhead) < oldVar*cost := by
  have h := mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ cost+overhead)
  nlinarith

end PRNG.CertifiedControl
````
