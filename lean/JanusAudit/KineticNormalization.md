# JanusAudit/KineticNormalization — source et preuves en Markdown

[Source Lean](KineticNormalization.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `fc6494651aad74f2b3678ff166bd2ef2b01d2179e98bcea4b163421a702f32af`.
- Déclarations de ce fichier dans le catalogue : **6**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.kinetic88_factorization`
- `JanusAudit.kinetic88_integral_product`
- `JanusAudit.kinetic89_radicals`
- `JanusAudit.kinetic89_gaussian_cancel`
- `JanusAudit.kinetic89_parameter_ratio`
- `JanusAudit.kinetic88_nonneg_iff`

## Portée enregistrée

Exact factorization of the literal (88) at fixed spatial coefficients; all real t,P,Q,f0 and velocities. At a fixed spatial point, t=m/(2\*kB\*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

Actual integral on R x (R x R), with explicit product Lebesgue measure, equals the product of three unevaluated one-dimensional Gaussian integrals times f0. No integrability or normalization premise; total Bochner integral convention. At a fixed spatial point, t=m/(2\*kB\*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

For t\>0, the real 3/2 power in (89) equals (t/pi)\*sqrt(t/pi). P,Q,n arbitrary reals; square roots are Lean real square roots. At a fixed spatial point, t=m/(2\*kB\*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

For t,P,Q\>0 and any real n, the printed coefficient cancels sqrt(pi/t)\*sqrt(pi/(t\*P))\*sqrt(pi/(t\*Q)) to n. Does not itself evaluate an integral. At a fixed spatial point, t=m/(2\*kB\*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

Algebraic identity (m/(2\*kB\*T0))/pi=m/(2\*pi\*kB\*T0), even for totalized real division; physical use requires nonzero denominators. At a fixed spatial point, t=m/(2\*kB\*T0), P=1+r^2/r0^2-rho^2/rho0^2, Q=1+r^2/r0^2. No coordinate-Jacobian proof, spatial mass, transport solution, Poisson closure or empirical validation. Candidate; full fresh compilation and two independent final reviews required.

For t,P,Q\>0, any real n and every velocity v, kinetic88 t P Q (kinetic89 t P Q n) v \>= 0 iff n \>= 0. No normalization or integral-value premise. Sign compatibility of (88)-(89) only; does not establish convergence, coordinate-Jacobian invariance, transport, Poisson closure, spatial mass or empirical validity. Fresh common compilation and two independent final reviews remain required.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Prod.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Source: src-2025-kinetic, corpus doc-d717dd21e86f, ASS 370:121 (2025),
PDF/printed page 7, unique occurrences (88)-(89). See the accompanying report.
At a fixed spatial point, t=m/(2*kB*T0), P=1+r²/r0²-rho²/rho0²,
Q=1+r²/r0². The velocity measure is explicitly three-dimensional product
Lebesgue measure in the printed principal-axis components (Cr,Cp,Cq).
No transport, Poisson equation, spatial integration or empirical premise.
-/

noncomputable section
open MeasureTheory

namespace JanusAudit

/-- Literal velocity dependence of (88), with spatial coefficients held fixed. -/
def kinetic88 (t P Q f0 : ℝ) (v : ℝ × (ℝ × ℝ)) : ℝ :=
  f0 * Real.exp (-t * (v.1 ^ 2 + P * v.2.1 ^ 2 + Q * v.2.2 ^ 2))

/-- Coefficient (89); half-powers are written as real square roots. -/
def kinetic89 (t P Q n : ℝ) : ℝ :=
  n * (t / Real.pi) ^ (3 / 2 : ℝ) * Real.sqrt Q * Real.sqrt P

theorem kinetic88_factorization (t P Q f0 : ℝ) (v : ℝ × (ℝ × ℝ)) :
    kinetic88 t P Q f0 v = f0 * (Real.exp (-t * v.1 ^ 2) *
      (Real.exp (-(t * P) * v.2.1 ^ 2) * Real.exp (-(t * Q) * v.2.2 ^ 2))) := by
  unfold kinetic88
  rw [show -t * (v.1 ^ 2 + P * v.2.1 ^ 2 + Q * v.2.2 ^ 2) =
    -t * v.1 ^ 2 + (-(t * P) * v.2.1 ^ 2 + -(t * Q) * v.2.2 ^ 2) by ring]
  rw [Real.exp_add, Real.exp_add]

/-- Actual product integral reduction, not a hypothesis about the desired density.
Integrability and the Gaussian evaluations are supplied in KineticGaussian. -/
theorem kinetic88_integral_product (t P Q f0 : ℝ) :
    (∫ v, kinetic88 t P Q f0 v ∂(volume.prod (volume.prod volume))) =
      f0 * ((∫ x : ℝ, Real.exp (-t * x ^ 2)) *
        ((∫ y : ℝ, Real.exp (-(t * P) * y ^ 2)) *
          (∫ z : ℝ, Real.exp (-(t * Q) * z ^ 2)))) := by
  simp_rw [kinetic88_factorization]
  rw [integral_mul_left,
    integral_prod_mul (fun x : ℝ => Real.exp (-t * x ^ 2))
      (fun v : ℝ × ℝ => Real.exp (-(t * P) * v.1 ^ 2) * Real.exp (-(t * Q) * v.2 ^ 2)),
    integral_prod_mul (fun y : ℝ => Real.exp (-(t * P) * y ^ 2))
      (fun z : ℝ => Real.exp (-(t * Q) * z ^ 2))]

/-- Reconcile the printed real exponent 3/2 with a radical expression. -/
theorem kinetic89_radicals (t P Q n : ℝ) (ht : 0 < t) :
    kinetic89 t P Q n =
      n * ((t / Real.pi) * Real.sqrt (t / Real.pi)) * Real.sqrt Q * Real.sqrt P := by
  unfold kinetic89
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (div_pos ht Real.pi_pos), Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Cancellation of the three Gaussian factors with exactly the printed coefficient. -/
theorem kinetic89_gaussian_cancel (t P Q n : ℝ)
    (ht : 0 < t) (hP : 0 < P) (hQ : 0 < Q) :
    kinetic89 t P Q n * (Real.sqrt (Real.pi / t) *
      (Real.sqrt (Real.pi / (t * P)) * Real.sqrt (Real.pi / (t * Q)))) = n := by
  rw [kinetic89_radicals t P Q n ht]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have ht0 : t ≠ 0 := ne_of_gt ht
  have h1 : Real.sqrt (t / Real.pi) * Real.sqrt (Real.pi / t) = 1 := by
    rw [← Real.sqrt_mul (le_of_lt (div_pos ht Real.pi_pos))]
    field_simp
  have h2 : Real.sqrt P * Real.sqrt (Real.pi / (t * P)) = Real.sqrt (Real.pi / t) := by
    rw [← Real.sqrt_mul (le_of_lt hP)]
    congr 1
    field_simp
    ring
  have h3 : Real.sqrt Q * Real.sqrt (Real.pi / (t * Q)) = Real.sqrt (Real.pi / t) := by
    rw [← Real.sqrt_mul (le_of_lt hQ)]
    congr 1
    field_simp
    ring
  calc
    _ = n * (t / Real.pi) *
        (Real.sqrt (t / Real.pi) * Real.sqrt (Real.pi / t)) *
        (Real.sqrt P * Real.sqrt (Real.pi / (t * P))) *
        (Real.sqrt Q * Real.sqrt (Real.pi / (t * Q))) := by ring
    _ = n * (t / Real.pi) * (Real.sqrt (Real.pi / t)) ^ 2 := by rw [h1, h2, h3]; ring
    _ = n := by rw [Real.sq_sqrt (le_of_lt (div_pos Real.pi_pos ht))]; field_simp

/-- Physical parameter substitution into t/pi, without changing any constants. -/
theorem kinetic89_parameter_ratio (m kB T0 : ℝ) :
    (m / (2 * kB * T0)) / Real.pi = m / (2 * Real.pi * kB * T0) := by
  rw [div_div]
  congr 1
  ring

/-- Positivity obligation for the coefficient (89) substituted into (88).
On the positive quadratic domain, the sign of the density at every velocity
is exactly the sign of n. This does not assume or establish normalization. -/
theorem kinetic88_nonneg_iff (t P Q n : ℝ) (v : ℝ × (ℝ × ℝ))
    (ht : 0 < t) (hP : 0 < P) (hQ : 0 < Q) :
    0 ≤ kinetic88 t P Q (kinetic89 t P Q n) v ↔ 0 ≤ n := by
  unfold kinetic88
  rw [mul_nonneg_iff_of_pos_right (Real.exp_pos _), kinetic89_radicals t P Q n ht]
  have htpi : 0 < (t / Real.pi) * Real.sqrt (t / Real.pi) := by positivity
  rw [mul_nonneg_iff_of_pos_right (Real.sqrt_pos.2 hP),
    mul_nonneg_iff_of_pos_right (Real.sqrt_pos.2 hQ),
    mul_nonneg_iff_of_pos_right htpi]

end JanusAudit
````
