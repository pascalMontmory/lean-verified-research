# SchwarzschildHilbert/DrosteRadialAcceleration — source et preuves en Markdown

[Source Lean](DrosteRadialAcceleration.lean) · [Formules et portée](../../docs/schwarzschild-hilbert.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `7a018081f5f134ec1ee2f65d4feadd4027973abb163b40f91c2519eeb4b03335`.
- Déclarations de ce fichier dans le catalogue : **6**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `SchwarzschildHilbert.drosteF_pos`
- `SchwarzschildHilbert.droste_energy_of_integrals`
- `SchwarzschildHilbert.drosteRadialEnergy_contDiffOn`
- `SchwarzschildHilbert.drosteRadialEnergy_hasDerivAt`
- `SchwarzschildHilbert.drosteRadialEnergy_deriv_half`
- `SchwarzschildHilbert.droste_radial_acceleration_of_integrals`

## Portée enregistrée

For real alpha\>0 and x\>alpha, f(x)=1-alpha/x is strictly positive; no trajectory hypothesis.

Pointwise T1b: alpha\>0, x\>alpha and exactly (13)-(14) for real A,B,v,w imply v^2=F(x). No division by v or B; no differential or dynamical conclusion.

For fixed real alpha,A,B and alpha\>0, F(x)=f(x)^2\*(1-f(x)\*(A+B^2/x^2)) is C1 on (alpha,infinity). No assumed derivative formula.

For real alpha,A,B and x!=0, explicit ordinary derivative of F obtained by product and quotient rules. This auxiliary rational identity has a larger algebraic domain than the final physical-sector contract.

T3c on alpha\>0,x\>alpha: F prime(x)/2=3\*alpha\*F(x)/(2\*x^2\*f(x))-alpha\*f(x)/(2\*x^2)+B^2\*f(x)^3/x^3. Derived derivative identity, without assuming acceleration.

Main radial implication only: alpha\>0,A\>0,B fixed reals; I open connected, r C2 on I with two distinct values, phi C1 on I, r\>alpha, (13)-(14) everywhere on I imply (16) everywhere on I, including stationary points. Equatorial theta=pi/2 already reduced; derivatives are coordinate time. Reuses integrated scalar T2 with u=r,D=(alpha,infinity), proving F C1 and energy relation. No density or target acceleration premise; no division by radial velocity or B. A\>0 and phi C1 retained explicitly although the radial algebra uses weaker assumptions. Excludes angular equation (15), full (11), T4, affine dynamics, constant radius, horizon, stability and empirical validity.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import SchwarzschildHilbert.FirstIntegralNonconstant
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Droste (1917), KNAW Proceedings 19 I, printed p.203 / PDF p.8,
equations (13), (14), (16); KNAW facsimile dated 2010-09-24, SHA256
664bd11de898adddde71d932e2ae6d2b30115caf51f732377053cc63dde0086e.
Internal bridge: turning-points NOTE v2, sections 2 (T1b) and 4 (T3c).
Only the exterior equatorial coordinate-time radial implication is proved.
The nonconstant C2 radius and connected time domain are essential to T2.
No density premise, division by radial velocity or B, affine-time claim,
angular equation, horizon extension or physical validation is included.
-/

namespace SchwarzschildHilbert

open Set

noncomputable def drosteF (α : ℝ) (x : ℝ) : ℝ := 1 - α / x

noncomputable def drosteRadialEnergy (α A B : ℝ) (x : ℝ) : ℝ :=
  drosteF α x ^ 2 * (1 - drosteF α x * (A + B ^ 2 / x ^ 2))

/-- Exterior denominators are strictly positive. -/
theorem drosteF_pos {α x : ℝ} (hα : 0 < α) (hx : α < x) :
    0 < drosteF α x := by
  have hxpos : 0 < x := lt_trans hα hx
  exact sub_pos.mpr ((div_lt_one hxpos).mpr hx)

/-- T1b, pointwise elimination of the angular velocity from (13)-(14). -/
theorem droste_energy_of_integrals {α A B x v w : ℝ}
    (hα : 0 < α) (hx : α < x)
    (h13 : 1 / drosteF α x - v ^ 2 / drosteF α x ^ 3 -
      x ^ 2 * w ^ 2 / drosteF α x ^ 2 = A)
    (h14 : x ^ 2 * w / drosteF α x = B) :
    v ^ 2 = drosteRadialEnergy α A B x := by
  have hx0 : x ≠ 0 := ne_of_gt (lt_trans hα hx)
  have hf0 : drosteF α x ≠ 0 := ne_of_gt (drosteF_pos hα hx)
  have hw : w = B * drosteF α x / x ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hx0)).mpr
    have h := (div_eq_iff hf0).mp h14
    nlinarith [h]
  rw [hw] at h13
  unfold drosteRadialEnergy
  rw [← h13]
  field_simp [hx0, hf0]
  ring

/-- F is C1 on the exterior radial interval; parameters are fixed reals. -/
theorem drosteRadialEnergy_contDiffOn (α A B : ℝ) (hα : 0 < α) :
    ContDiffOn ℝ 1 (drosteRadialEnergy α A B) (Ioi α) := by
  have hx0 : ∀ x ∈ Ioi α, x ≠ 0 := fun x hx => ne_of_gt (lt_trans hα hx)
  have hf : ContDiffOn ℝ 1 (drosteF α) (Ioi α) :=
    contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id hx0)
  exact (hf.pow 2).mul (contDiffOn_const.sub
    (hf.mul (contDiffOn_const.add
      (contDiffOn_const.div (contDiffOn_id.pow 2)
        (fun x hx => pow_ne_zero 2 (hx0 x hx))))))

/-- Ordinary derivative of the rational F, before the T3c rearrangement. -/
theorem drosteRadialEnergy_hasDerivAt (α A B x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (drosteRadialEnergy α A B)
      (2 * drosteF α x * (α / x ^ 2) *
          (1 - drosteF α x * (A + B ^ 2 / x ^ 2)) -
        drosteF α x ^ 2 * ((α / x ^ 2) * (A + B ^ 2 / x ^ 2) -
          drosteF α x * (2 * B ^ 2 / x ^ 3))) x := by
  have hf : HasDerivAt (drosteF α) (α / x ^ 2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub
      ((hasDerivAt_const x α).div (hasDerivAt_id x) hx) using 1
    dsimp
    ring
  have hg : HasDerivAt (fun y : ℝ => A + B ^ 2 / y ^ 2)
      (-(2 * B ^ 2 / x ^ 3)) x := by
    convert (hasDerivAt_const x A).add
      ((hasDerivAt_const x (B ^ 2)).div ((hasDerivAt_id x).pow 2)
        (pow_ne_zero 2 hx)) using 1
    field_simp
    ring
  convert (hf.pow 2).mul ((hasDerivAt_const x (1 : ℝ)).sub (hf.mul hg)) using 1
  ring

/-- T3c, a derived identity with no assumption about an acceleration. -/
theorem drosteRadialEnergy_deriv_half (α A B x : ℝ)
    (hα : 0 < α) (hx : α < x) :
    deriv (drosteRadialEnergy α A B) x / 2 =
      3 * α * drosteRadialEnergy α A B x / (2 * x ^ 2 * drosteF α x) -
        α * drosteF α x / (2 * x ^ 2) + B ^ 2 * drosteF α x ^ 3 / x ^ 3 := by
  have hx0 : x ≠ 0 := ne_of_gt (lt_trans hα hx)
  have hf0 : drosteF α x ≠ 0 := ne_of_gt (drosteF_pos hα hx)
  rw [(drosteRadialEnergy_hasDerivAt α A B x hx0).deriv]
  unfold drosteRadialEnergy
  field_simp [hx0, hf0]
  ring

/-- (13)-(14) imply (16) everywhere on I, including zeros of the radial velocity.
The C1 angular regularity and A>0 retain the requested temporal-sector contract;
the scalar radial argument does not need their full strength. -/
theorem droste_radial_acceleration_of_integrals
    (α A B : ℝ) (I : Set ℝ) (r φ : ℝ → ℝ)
    (hα : 0 < α) (_hA : 0 < A)
    (hIo : IsOpen I) (hIc : IsConnected I)
    (hr : ContDiffOn ℝ 2 r I) (_hφ : ContDiffOn ℝ 1 φ I)
    (hrange : ∀ t ∈ I, α < r t)
    (hnc : ∃ s ∈ I, ∃ t ∈ I, r s ≠ r t)
    (h13 : ∀ t ∈ I, 1 / drosteF α (r t) -
      deriv r t ^ 2 / drosteF α (r t) ^ 3 -
      r t ^ 2 * deriv φ t ^ 2 / drosteF α (r t) ^ 2 = A)
    (h14 : ∀ t ∈ I, r t ^ 2 * deriv φ t / drosteF α (r t) = B) :
    ∀ t ∈ I, deriv (deriv r) t =
      -α * drosteF α (r t) / (2 * r t ^ 2) +
        3 * α * deriv r t ^ 2 / (2 * r t ^ 2 * drosteF α (r t)) +
        r t * drosteF α (r t) * deriv φ t ^ 2 := by
  have henergy : ∀ t ∈ I, deriv r t ^ 2 = drosteRadialEnergy α A B (r t) :=
    fun t ht => droste_energy_of_integrals hα (hrange t ht) (h13 t ht) (h14 t ht)
  have ht2 := second_order_of_first_integral_nonconstant I (Ioi α)
    (drosteRadialEnergy α A B) r hIo hIc isOpen_Ioi ordConnected_Ioi
    (drosteRadialEnergy_contDiffOn α A B hα) hr
    (fun t ht => hrange t ht) hnc henergy
  intro t ht
  have hx0 : r t ≠ 0 := ne_of_gt (lt_trans hα (hrange t ht))
  have hf0 : drosteF α (r t) ≠ 0 := ne_of_gt (drosteF_pos hα (hrange t ht))
  have hw : deriv φ t = B * drosteF α (r t) / r t ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hx0)).mpr
    have h := (div_eq_iff hf0).mp (h14 t ht)
    nlinarith [h]
  rw [ht2 t ht, drosteRadialEnergy_deriv_half α A B (r t) hα (hrange t ht),
    ← henergy t ht, hw]
  field_simp [hx0, hf0]
  ring

end SchwarzschildHilbert
````
