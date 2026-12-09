# SchwarzschildHilbert/TimePreserved — source et preuves en Markdown

[Source Lean](TimePreserved.lean) · [Formules et portée](../../docs/schwarzschild-hilbert.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `ab3380283132c43d81c445b9c2508a1956b90428aea0b6f11d3bc3fabe46f479`.
- Déclarations de ce fichier dans le catalogue : **14**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `SchwarzschildHilbert.eq16_punctured_match`
- `SchwarzschildHilbert.eq16_zero`
- `SchwarzschildHilbert.eq16_det_product`
- `SchwarzschildHilbert.eq16_det_zero`
- `SchwarzschildHilbert.eq16_det_punctured`
- `SchwarzschildHilbert.eq16_time_smooth`
- `SchwarzschildHilbert.eq16_angular_smooth`
- `SchwarzschildHilbert.eq16_coefficients_smooth`
- `SchwarzschildHilbert.eq16_kernel_zero`
- `SchwarzschildHilbert.eq16_symmetric`
- `SchwarzschildHilbert.eq16_det_all`
- `SchwarzschildHilbert.eq16_coefficients_smooth_four_coordinates`
- `SchwarzschildHilbert.eq16_kernel_zero_axis`
- `SchwarzschildHilbert.eq16_radial_probe`

## Portée enregistrée

R,c,rho,theta real; rho nonzero. Defined extended matrix equals the four printed coefficients of (16). No pullback from (1)/(10). No curvature, global extension, causal or empirical validation.

R,c,theta real. At rho=0 the defined extension equals diag(0,-2R^2,-R^2,-R^2\*sin(theta)^2); no evaluation of an ordinary quotient at zero. No curvature, global extension, causal or empirical validation.

All four parameters real. Determinant equals the exact product of the defined diagonal coefficients. No curvature, global extension, causal or empirical validation.

R,c,theta real. Determinant of the defined extension at rho=0 is zero. No curvature, global extension, causal or empirical validation.

R,c,rho,theta real, rho nonzero. det = -c^2\*R^6\*(1+log(cosh rho))^4\*tanh(rho)^2\*sin(theta)^2. No curvature, global extension, causal or empirical validation.

For each constant real c, the temporal coefficient is C-infinity on the real line; positivity of its denominator is derived. No curvature, global extension, causal or empirical validation.

For each constant real R, the angular coefficient is C-infinity on the real line. No curvature, global extension, causal or empirical validation.

For real constants R,c and each pair of indices, the defined coefficients are jointly C-infinity in (rho,theta), including zero. No curvature, global extension, causal or empirical validation.

R nonzero, sin(theta) nonzero, c real, v real four-vector. Kernel at rho=0 iff v1=v2=v3=0. Exact matrix action, not isotropic cone. No curvature, global extension, causal or empirical validation.

All four parameters real. The defined matrix equals its transpose; no nondegeneracy assertion. No curvature, global extension, causal or empirical validation.

All four parameters real, including rho=0. det = -c^2\*R^6\*(1+log(cosh rho))^4\*tanh(rho)^2\*sin(theta)^2; zero treated separately. No curvature, global extension, causal or empirical validation.

Real constants R,c, each pair of indices; C-infinity coefficients in ((t,rho),(theta,phi)). No construction of a global manifold. No curvature, global extension, causal or empirical validation.

R\>0, 0\<theta\<pi, c real. Kernel at rho=0 consists exactly of vectors (a,0,0,0). No Matrix.rank or finrank calculation. No curvature, global extension, causal or empirical validation.

Exact witness R=c=1,rho=0,theta=pi/2: extended matrix sends radial basis vector to -2 times itself; Lean totalized printed expression sends it to zero. The latter is not source-defined at zero. No curvature, global extension, causal or empirical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import SchwarzschildHilbert.RadialRegularity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Revision of the archived TimePreservedCandidate-v2, based on aefd14523945249f3a4020d53ddddcabf0339a1d.
Petit--D'Agostini 2015, author copy v2, PDF p.7, equation (16).
Source SHA256: e6b6ba9d9347fc704a34e652a32377725e15a919d8430bc8013fe6a38c5ad7bb.
Coordinates ordered (t,rho,theta,phi); time is retained. No Janus assumption.
Only coefficient identities, smoothness and the exact kernel are asserted.
No formal rank, signature, pullback, curvature or global geometry claim.
See reports/research/schwarzschild-hilbert/20261128-eq16-time-preserved-aefd145/REPORT.md.
-/

namespace SchwarzschildHilbert

noncomputable def eq16Time (c rho : ℝ) : ℝ :=
  c ^ 2 * Real.log (Real.cosh rho) / (1 + Real.log (Real.cosh rho))

noncomputable def eq16Angular (R rho : ℝ) : ℝ :=
  R ^ 2 * (1 + Real.log (Real.cosh rho)) ^ 2

noncomputable def eq16Extended (R c rho theta : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![eq16Time c rho, -radialCoefficientExtension R rho,
    -eq16Angular R rho, -eq16Angular R rho * Real.sin theta ^ 2]

noncomputable def eq16Printed (R c rho theta : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![eq16Time c rho,
    -(R ^ 2 * ((1 + Real.log (Real.cosh rho)) / Real.log (Real.cosh rho)) *
      Real.tanh rho ^ 2), -eq16Angular R rho,
    -eq16Angular R rho * Real.sin theta ^ 2]

theorem eq16_punctured_match (R c rho theta : ℝ) (hrho : rho ≠ 0) :
    eq16Extended R c rho theta = eq16Printed R c rho theta := by
  simp only [eq16Extended, eq16Printed, radialCoefficientExtension_eq R rho hrho]

theorem eq16_zero (R c theta : ℝ) :
    eq16Extended R c 0 theta =
      Matrix.diagonal ![0, -(2 * R ^ 2), -(R ^ 2), -(R ^ 2) * Real.sin theta ^ 2] := by
  simp [eq16Extended, eq16Time, eq16Angular, radialCoefficientExtension_zero]

theorem eq16_det_product (R c rho theta : ℝ) :
    (eq16Extended R c rho theta).det =
      -eq16Time c rho * radialCoefficientExtension R rho *
        eq16Angular R rho ^ 2 * Real.sin theta ^ 2 := by
  simp [eq16Extended, Matrix.det_diagonal, Fin.prod_univ_succ]
  ring

theorem eq16_det_zero (R c theta : ℝ) : (eq16Extended R c 0 theta).det = 0 := by
  rw [eq16_det_product]
  simp [eq16Time]

theorem eq16_det_punctured (R c rho theta : ℝ) (hrho : rho ≠ 0) :
    (eq16Extended R c rho theta).det =
      -(c ^ 2) * R ^ 6 * (1 + Real.log (Real.cosh rho)) ^ 4 *
        Real.tanh rho ^ 2 * Real.sin theta ^ 2 := by
  have hL : 0 < Real.log (Real.cosh rho) :=
    Real.log_pos (Real.one_lt_cosh.mpr hrho)
  have hD : 1 + Real.log (Real.cosh rho) ≠ 0 := ne_of_gt (by linarith)
  rw [eq16_det_product, radialCoefficientExtension_eq R rho hrho]
  unfold eq16Time eq16Angular
  field_simp [ne_of_gt hL, hD]
  ring

theorem eq16_time_smooth (c : ℝ) : ContDiff ℝ ⊤ (eq16Time c) := by
  have hL : ContDiff ℝ ⊤ (fun rho : ℝ => Real.log (Real.cosh rho)) :=
    Real.contDiff_cosh.log (fun rho => ne_of_gt (Real.cosh_pos rho))
  have hD : ∀ rho : ℝ, 1 + Real.log (Real.cosh rho) ≠ 0 := by
    intro rho
    have h := Real.log_nonneg (Real.one_le_cosh rho)
    linarith
  exact (contDiff_const.mul hL).div (contDiff_const.add hL) hD

theorem eq16_angular_smooth (R : ℝ) : ContDiff ℝ ⊤ (eq16Angular R) := by
  exact contDiff_const.mul ((contDiff_const.add
    (Real.contDiff_cosh.log (fun rho => ne_of_gt (Real.cosh_pos rho)))).pow 2)

/-- Joint smoothness in (rho,theta), including rho=0; t and phi are absent. -/
theorem eq16_coefficients_smooth (R c : ℝ) (i j : Fin 4) :
    ContDiff ℝ ⊤ (fun x : ℝ × ℝ => eq16Extended R c x.1 x.2 i j) := by
  have ht := (eq16_time_smooth c).comp (contDiff_fst : ContDiff ℝ ⊤ (Prod.fst : ℝ × ℝ → ℝ))
  have hr := (contDiff_radialCoefficientExtension R).comp
    (contDiff_fst : ContDiff ℝ ⊤ (Prod.fst : ℝ × ℝ → ℝ))
  have ha := (eq16_angular_smooth R).comp
    (contDiff_fst : ContDiff ℝ ⊤ (Prod.fst : ℝ × ℝ → ℝ))
  have hs := Real.contDiff_sin.comp
    (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : ℝ × ℝ → ℝ))
  fin_cases i <;> fin_cases j <;>
    simp [eq16Extended, Matrix.diagonal_apply] <;>
    first | exact ht | exact hr.neg | exact hr | exact ha.neg | exact ha |
      exact ha.neg.mul (hs.pow 2) | exact (ha.mul (hs.pow 2)).neg |
      exact ha.mul (hs.pow 2) | exact contDiff_const

/-- The exact kernel criterion; nonzero spatial coefficients are proved from hR, hs. -/
theorem eq16_kernel_zero (R c theta : ℝ) (hR : R ≠ 0)
    (hs : Real.sin theta ≠ 0) (v : Fin 4 → ℝ) :
    (eq16Extended R c 0 theta).mulVec v = 0 ↔
      v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  rw [eq16_zero]
  constructor
  · intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simpa [Matrix.mulVec_diagonal, hR, hs, mul_eq_zero] using And.intro h1 (And.intro h2 h3)
  · rintro ⟨h1, h2, h3⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal, h1, h2, h3]

/-- Symmetry of the defined coefficient matrix, without nondegeneracy. -/
theorem eq16_symmetric (R c rho theta : ℝ) :
    (eq16Extended R c rho theta).transpose = eq16Extended R c rho theta := by
  exact Matrix.diagonal_transpose _

/-- Global determinant identity: the zero case is evaluated separately. -/
theorem eq16_det_all (R c rho theta : ℝ) :
    (eq16Extended R c rho theta).det =
      -(c ^ 2) * R ^ 6 * (1 + Real.log (Real.cosh rho)) ^ 4 *
        Real.tanh rho ^ 2 * Real.sin theta ^ 2 := by
  by_cases hrho : rho = 0
  · subst rho
    simp [eq16_det_zero]
  · exact eq16_det_punctured R c rho theta hrho

/-- Full coordinate dependence, represented by x=((t,rho),(theta,phi)). -/
theorem eq16_coefficients_smooth_four_coordinates (R c : ℝ) (i j : Fin 4) :
    ContDiff ℝ ⊤ (fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
      eq16Extended R c x.1.2 x.2.1 i j) := by
  have hr : ContDiff ℝ ⊤
      (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.2) :=
    contDiff_snd.comp contDiff_fst
  have ht : ContDiff ℝ ⊤
      (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hp : ContDiff ℝ ⊤
      (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1.2, x.2.1)) := hr.prod ht
  exact ContDiff.comp
    (g := fun y : ℝ × ℝ => eq16Extended R c y.1 y.2 i j)
    (f := fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1.2, x.2.1))
    (eq16_coefficients_smooth R c i j) hp

/-- Exact temporal-axis criterion on the physical angular chart.
This does not assert a formal Matrix.rank or Module.finrank calculation. -/
theorem eq16_kernel_zero_axis (R c theta : ℝ) (hR : 0 < R)
    (ht0 : 0 < theta) (htpi : theta < Real.pi) (v : Fin 4 → ℝ) :
    (eq16Extended R c 0 theta).mulVec v = 0 ↔
      ∃ a : ℝ, v = ![a, 0, 0, 0] := by
  rw [eq16_kernel_zero R c theta (ne_of_gt hR)
    (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht0 htpi))]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨v 0, ?_⟩
    funext i
    fin_cases i <;> simp [h1, h2, h3]
  · rintro ⟨a, rfl⟩
    simp

/-- Exact discriminator for the smooth extension versus totalized raw division.
The second matrix is Lean's value at zero, not a source-defined metric there. -/
theorem eq16_radial_probe :
    (eq16Extended 1 1 0 (Real.pi / 2)).mulVec ![0, 1, 0, 0] = ![0, -2, 0, 0] ∧
    (eq16Printed 1 1 0 (Real.pi / 2)).mulVec ![0, 1, 0, 0] = 0 := by
  constructor
  · rw [eq16_zero]
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec_diagonal]
  · funext i
    fin_cases i <;>
      norm_num [eq16Printed, eq16Time, eq16Angular, Matrix.mulVec_diagonal]

end SchwarzschildHilbert
````
