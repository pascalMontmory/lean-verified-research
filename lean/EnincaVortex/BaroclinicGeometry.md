# EnincaVortex/BaroclinicGeometry — source et preuves en Markdown

[Source Lean](BaroclinicGeometry.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `1fa7297a10498fcf875063b41d3fab29be4141fb21b55e73972abc65575e93d2`.
- Déclarations de ce fichier dans le catalogue : **13**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaVortex.Baroclinic.parallel_right`
- `EnincaVortex.Baroclinic.parallel_left`
- `EnincaVortex.Baroclinic.meridional`
- `EnincaVortex.Baroclinic.radial_zero`
- `EnincaVortex.Baroclinic.meridional_zero_iff`
- `EnincaVortex.Baroclinic.torque_free_product`
- `EnincaVortex.Baroclinic.angular_momentum_derivative`
- `EnincaVortex.Baroclinic.expansion_decreases`
- `EnincaVortex.Baroclinic.exact_local_witness`
- `EnincaVortex.Baroclinic.no_universal_growth`
- `EnincaVortex.Baroclinic.radius_floor_bound`
- `EnincaVortex.Baroclinic.particle_swirl_derivative`
- `EnincaVortex.Baroclinic.steady_local_witness`

## Portée enregistrée

For arbitrary real rho,c and a, B(rho,a,c\*a)=0; algebra only at rho=0.

For arbitrary real rho,c and a, B(rho,c\*a,a)=0; includes zero-gradient cases.

Coordinate identity for two meridional gradients.

Purely radial gradients yield zero production.

rho≠0: production zero iff az\*pr=ar\*pz.

r≠0 and a+u\*v/r=0 imply u\*v+r\*a=0; algebraic Euler component.

HasDerivAt R u t, HasDerivAt V a t, R(t)≠0 and azimuthal Euler imply HasDerivAt (R\*V) 0 t.

r,u,v\>0 and azimuthal Euler imply acceleration a\<0.

Exact rational point of W1: rho=2, gradients (2,0,0),(2,0,1), B\_theta=-1/2, u=v=r=1,a=-1.

Refutation of universal positive acceleration from nonzero B and scalar azimuthal Euler; PDE realization is analytic in S4.

rmin\>0, rmin≤r, r\*v=ell imply |v|≤|ell|/rmin.

1+t≠0 implies derivative of s/(1+t) is -s/(1+t)^2.

Exact point of W5: rho=1, gradients (0,0,1),(1,0,0), B\_theta=1, u=0,v=r=1,a=0. Full PDE verification remains analytic.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
EV-005 candidate v1, base 6de7866d51203152b3e6b5c453ae06a0ae1022ed.
source_id: ev-source-ev005-baroclinic-v1; corpus_id: ev-corpus-ev005-baroclinic-v1.
Locators S1--S6: docs/programs/enincavortex/BAROCLINIC-GEOMETRY-EV005.md.
Components are in an oriented orthonormal (e_r,e_theta,e_z) frame, r > 0.
The coordinate algebra does not formalize a PDE solution or thermodynamics.
Physical density is positive; some algebraic identities hold without this premise.
-/
namespace EnincaVortex.Baroclinic

noncomputable section

abbrev Components := ℝ × ℝ × ℝ

def scale (c : ℝ) (a : Components) : Components :=
  (c * a.1, c * a.2.1, c * a.2.2)

def production (rho : ℝ) (a b : Components) : Components :=
  ((a.2.1 * b.2.2 - a.2.2 * b.2.1) / rho ^ 2,
   (a.2.2 * b.1 - a.1 * b.2.2) / rho ^ 2,
   (a.1 * b.2.1 - a.2.1 * b.1) / rho ^ 2)

-- S2: includes the zero-gradient cases, without division by a gradient.
theorem parallel_right (rho c : ℝ) (a : Components) :
    production rho a (scale c a) = (0, 0, 0) := by
  apply Prod.ext
  · dsimp [production, scale]; ring
  · apply Prod.ext <;> dsimp [production, scale] <;> ring

theorem parallel_left (rho c : ℝ) (a : Components) :
    production rho (scale c a) a = (0, 0, 0) := by
  apply Prod.ext
  · dsimp [production, scale]; ring
  · apply Prod.ext <;> dsimp [production, scale] <;> ring

theorem meridional (rho ar az pr pz : ℝ) :
    production rho (ar, 0, az) (pr, 0, pz) =
      (0, (az * pr - ar * pz) / rho ^ 2, 0) := by
  simp [production]

theorem radial_zero (rho ar pr : ℝ) :
    production rho (ar, 0, 0) (pr, 0, 0) = (0, 0, 0) := by
  simp [production]

theorem meridional_zero_iff (rho ar az pr pz : ℝ) (h : rho ≠ 0) :
    production rho (ar, 0, az) (pr, 0, pz) = (0, 0, 0) ↔
      az * pr = ar * pz := by
  simp [production, div_eq_zero_iff, pow_ne_zero 2 h, sub_eq_zero]

-- S3: acceleration is constrained by azimuthal Euler, not by the conclusion.
theorem torque_free_product (r u v a : ℝ) (hr : r ≠ 0)
    (euler : a + u * v / r = 0) : u * v + r * a = 0 := by
  have h := (eq_neg_iff_add_eq_zero.mpr euler)
  rw [h]
  field_simp [hr]
  ring

theorem angular_momentum_derivative (R V : ℝ → ℝ) (t u a : ℝ)
    (hR : HasDerivAt R u t) (hV : HasDerivAt V a t)
    (hr : R t ≠ 0) (euler : a + u * V t / R t = 0) :
    HasDerivAt (fun s => R s * V s) 0 t := by
  have hz := torque_free_product (R t) u (V t) a hr euler
  convert hR.mul hV using 1
  linarith

theorem expansion_decreases (r u v a : ℝ) (hr : 0 < r)
    (hu : 0 < u) (hv : 0 < v) (euler : a + u * v / r = 0) : a < 0 := by
  have hp := div_pos (mul_pos hu hv) hr
  linarith

-- S4: the field witness has precisely these values at t=0, r=1.
theorem exact_local_witness :
    production 2 (2, 0, 0) (2, 0, 1) = (0, -(1 / 2), 0) ∧
    (-(1 : ℝ) + 1 * 1 / 1 = 0) ∧ (-(1 : ℝ) < 0) := by
  norm_num [production]

theorem no_universal_growth :
    ¬ (∀ (rho r u v a ar az pr pz : ℝ),
      0 < rho → 0 < r → 0 < v →
      production rho (ar, 0, az) (pr, 0, pz) ≠ (0, 0, 0) →
      a + u * v / r = 0 → 0 < a) := by
  intro h
  have hb : production 2 (2, 0, 0) (2, 0, 1) ≠ (0, 0, 0) := by
    norm_num [production]
  have bad := h 2 1 1 1 (-1) 2 0 2 1 (by norm_num) (by norm_num)
    (by norm_num) hb (by norm_num)
  norm_num at bad

-- S5: a radius floor, not B alone, supplies a speed bound.
theorem radius_floor_bound (r rmin v ell : ℝ) (hmin : 0 < rmin)
    (hr : rmin ≤ r) (balance : r * v = ell) : |v| ≤ |ell| / rmin := by
  have hrpos : 0 < r := lt_of_lt_of_le hmin hr
  apply (le_div_iff hmin).2
  have heq : r * |v| = |ell| := by
    rw [← balance, abs_mul, abs_of_pos hrpos]
  nlinarith [abs_nonneg v]

-- S4: actual differentiation along the labelled particle, s > 0, t > -1.
theorem particle_swirl_derivative (s t : ℝ) (ht : 1 + t ≠ 0) :
    HasDerivAt (fun q : ℝ => s / (1 + q)) (-s / (1 + t) ^ 2) t := by
  have h : HasDerivAt (fun q : ℝ => 1 + q) 1 t :=
    (hasDerivAt_id t).const_add 1
  convert (h.inv ht).const_mul s using 1
  simp only [div_eq_mul_inv]
  ring

-- S4b: nonzero production and no acceleration in the closed steady witness.
theorem steady_local_witness :
    production 1 (0, 0, 1) (1, 0, 0) = (0, 1, 0) ∧
    ((0 : ℝ) + 0 * 1 / 1 = 0) ∧ ¬ (0 < (0 : ℝ)) := by
  norm_num [production]

end
end EnincaVortex.Baroclinic
````
