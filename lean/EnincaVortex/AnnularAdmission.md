# EnincaVortex/AnnularAdmission — source et preuves en Markdown

[Source Lean](AnnularAdmission.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `86f433ed44be78f16542a8bd5e8cde34c62dd2a5c5002855e9c3ffe7b1b3d21a`.
- Déclarations de ce fichier dans le catalogue : **12**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaVortex.AnnularAdmission.rational_derivatives`
- `EnincaVortex.AnnularAdmission.pressure_derivatives`
- `EnincaVortex.AnnularAdmission.planar_euler`
- `EnincaVortex.AnnularAdmission.radial_and_tangential_traces`
- `EnincaVortex.AnnularAdmission.vertical_and_wall`
- `EnincaVortex.AnnularAdmission.circle_integrand`
- `EnincaVortex.AnnularAdmission.circulation_eq`
- `EnincaVortex.AnnularAdmission.circulation_nonzero`
- `EnincaVortex.AnnularAdmission.annular_witness`
- `EnincaVortex.AnnularAdmission.fields_smooth`
- `EnincaVortex.AnnularAdmission.spatial_euler`
- `EnincaVortex.AnnularAdmission.cylindrical_certificate`

## Portée enregistrée

HasDerivAt of the two coordinate slices of (A\*x+B\*y)/(x^2+y^2); denominator nonzero. No fluid conclusion.

Two actual coordinate derivatives of the explicit scalar pressure. No momentum equation by itself.

Zero horizontal divergence, both stationary Euler momentum components, and zero local axial curl for the explicit field. Not general EV-E001/002.

Pointwise radial and tangential numerators -c,k. Not integrated surface fluxes.

Zero z derivatives of p,ux,uy and scalar equality 0=-dz p. uz=0 is the model definition, not an exported vector wall-trace theorem.

Actual derivatives of r\*cos(t),r\*sin(t) give u(gamma).gamma prime=k.

Actual interval integral along the parametrized circle equals 2\*pi\*k.

Nonzero circulation for k!=0; no volume vorticity or generation from rest.

Existence of one planar velocity-pressure triple satisfying local mass and two momentum equations, both cylindrical traces, and a nonzero circulation strictly inside a nonempty annulus. No joint C1, full 3D boundary problem or no-slip ground result.

Joint ContDiffAt real infinity of the two horizontal velocity components, zero vertical component and pressure at each Cartesian point off the axis.

Three-dimensional divergence and all three stationary force-free Euler momentum components, defined by actual coordinate derivatives, for the explicit fields.

Same named fields satisfy joint smoothness and four local equations on the closed annular cylinder, both impermeable horizontal walls, both cylindrical traces, a nonzero circulation on an interior circle, and inward/outward suction signs.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
EV-DRY002-A, source ev-source-dry002-annular-v1, S1-S5.
Force-free stationary incompressible Euler witness on an annular cylinder.
The ground is impermeable with slip, the axis is excluded, and circulation
is supplied at the inlet. This is not a no-slip ground-vortex construction.
-/
namespace EnincaVortex.AnnularAdmission
noncomputable section

def linearOverRadiusSq (A B x y : ℝ) : ℝ := (A*x+B*y)/(x^2+y^2)
def ux (c k x y : ℝ) : ℝ := linearOverRadiusSq (-c) (-k) x y
def uy (c k x y : ℝ) : ℝ := linearOverRadiusSq k (-c) x y
def pressure (rho c k p0 x y : ℝ) : ℝ :=
  p0 - rho*(c^2+k^2)/(2*(x^2+y^2))
def dx (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s => f s y) x
def dy (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s => f x s) y
def adv (c k : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ux c k x y * dx f x y + uy c k x y * dy f x y

theorem rational_derivatives (A B x y : ℝ) (hs : x^2+y^2 ≠ 0) :
    HasDerivAt (fun s => linearOverRadiusSq A B s y)
      ((A*(x^2+y^2)-(A*x+B*y)*(2*x))/(x^2+y^2)^2) x ∧
    HasDerivAt (fun s => linearOverRadiusSq A B x s)
      ((B*(x^2+y^2)-(A*x+B*y)*(2*y))/(x^2+y^2)^2) y := by
  constructor
  · convert (((hasDerivAt_id x).const_mul A).add_const (B*y)).div
      (((hasDerivAt_id x).pow 2).add_const (y^2)) hs using 1
    simp [linearOverRadiusSq]
  · convert (((hasDerivAt_id y).const_mul B).const_add (A*x)).div
      (((hasDerivAt_id y).pow 2).const_add (x^2)) hs using 1
    simp [linearOverRadiusSq]

theorem pressure_derivatives (rho c k p0 x y : ℝ) (hs : x^2+y^2 ≠ 0) :
    dx (pressure rho c k p0) x y = rho*(c^2+k^2)*x/(x^2+y^2)^2 ∧
    dy (pressure rho c k p0) x y = rho*(c^2+k^2)*y/(x^2+y^2)^2 := by
  have hx := (hasDerivAt_const x (rho*(c^2+k^2))).div
    ((((hasDerivAt_id x).pow 2).add_const (y^2)).const_mul 2)
    (mul_ne_zero (by norm_num) hs)
  have hy := (hasDerivAt_const y (rho*(c^2+k^2))).div
    ((((hasDerivAt_id y).pow 2).const_add (x^2)).const_mul 2)
    (mul_ne_zero (by norm_num) hs)
  constructor
  · change deriv (fun s => p0 - rho*(c^2+k^2)/(2*(s^2+y^2))) x = _
    convert (hx.const_sub p0).deriv using 1
    dsimp
    field_simp
    ring
  · change deriv (fun s => p0 - rho*(c^2+k^2)/(2*(x^2+s^2))) y = _
    convert (hy.const_sub p0).deriv using 1
    dsimp
    field_simp
    ring

theorem planar_euler (rho c k p0 x y : ℝ) (hs : x^2+y^2 ≠ 0) :
    dx (ux c k) x y + dy (uy c k) x y = 0 ∧
    rho * adv c k (ux c k) x y = -dx (pressure rho c k p0) x y ∧
    rho * adv c k (uy c k) x y = -dy (pressure rho c k p0) x y ∧
    dx (uy c k) x y - dy (ux c k) x y = 0 := by
  have hux := rational_derivatives (-c) (-k) x y hs
  have huy := rational_derivatives k (-c) x y hs
  have hp := pressure_derivatives rho c k p0 x y hs
  have h1 : dx (ux c k) x y = _ := hux.1.deriv
  have h2 : dy (ux c k) x y = _ := hux.2.deriv
  have h3 : dx (uy c k) x y = _ := huy.1.deriv
  have h4 : dy (uy c k) x y = _ := huy.2.deriv
  simp only [adv, h1, h2, h3, h4, hp.1, hp.2, ux, uy, linearOverRadiusSq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem radial_and_tangential_traces (c k x y : ℝ) (hs : x^2+y^2 ≠ 0) :
    x*ux c k x y + y*uy c k x y = -c ∧
    -y*ux c k x y + x*uy c k x y = k := by
  constructor <;> dsimp [ux, uy, linearOverRadiusSq] <;> field_simp <;> ring

-- Actual z derivatives: no vertical motion or artificial body force.
theorem vertical_and_wall (rho c k p0 x y z : ℝ) :
    deriv (fun _ : ℝ => pressure rho c k p0 x y) z = 0 ∧
    deriv (fun _ : ℝ => ux c k x y) z = 0 ∧
    deriv (fun _ : ℝ => uy c k x y) z = 0 ∧
    (0 : ℝ) = -deriv (fun _ : ℝ => pressure rho c k p0 x y) z := by
  simp

def circleX (r t : ℝ) : ℝ := r * Real.cos t
def circleY (r t : ℝ) : ℝ := r * Real.sin t
def circulation (c k r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2*Real.pi),
    (ux c k (circleX r t) (circleY r t) * deriv (circleX r) t +
     uy c k (circleX r t) (circleY r t) * deriv (circleY r) t)

theorem circle_integrand (c k r t : ℝ) (hr : r ≠ 0) :
    ux c k (circleX r t) (circleY r t) * deriv (circleX r) t +
    uy c k (circleX r t) (circleY r t) * deriv (circleY r) t = k := by
  have hs : (circleX r t)^2+(circleY r t)^2 = r^2 := by
    dsimp [circleX, circleY]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have ht := (radial_and_tangential_traces c k (circleX r t) (circleY r t)
    (by rw [hs]; exact pow_ne_zero 2 hr)).2
  have hx : deriv (circleX r) t = -circleY r t := by
    change deriv (fun s => r * Real.cos s) t = -(r * Real.sin t)
    simpa only [mul_neg] using ((Real.hasDerivAt_cos t).const_mul r).deriv
  have hy : deriv (circleY r) t = circleX r t := by
    exact ((Real.hasDerivAt_sin t).const_mul r).deriv
  rw [hx, hy]
  nlinarith only [ht]

theorem circulation_eq (c k r : ℝ) (hr : r ≠ 0) :
    circulation c k r = 2*Real.pi*k := by
  unfold circulation
  simp_rw [circle_integrand c k r _ hr]
  simp

theorem circulation_nonzero (c k r : ℝ) (hk : k ≠ 0) (hr : r ≠ 0) :
    circulation c k r ≠ 0 := by
  rw [circulation_eq c k r hr]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hk

-- One witness satisfies the local equations, both cylindrical traces, and
-- a nonzero circulation on a circle strictly inside a nonempty annulus.
theorem annular_witness (rho c k p0 r0 R : ℝ)
    (hr0 : 0 < r0) (hR : r0 < R) (hk : k ≠ 0) :
    ∃ f g p : ℝ → ℝ → ℝ,
      (∀ x y, r0^2 ≤ x^2+y^2 → x^2+y^2 ≤ R^2 →
        dx f x y + dy g x y = 0 ∧
        rho*(f x y*dx f x y+g x y*dy f x y) = -dx p x y ∧
        rho*(f x y*dx g x y+g x y*dy g x y) = -dy p x y) ∧
      (∀ r x y, (r = r0 ∨ r = R) → x^2+y^2 = r^2 →
        (x*f x y+y*g x y)/r = -c/r ∧
        (-y*f x y+x*g x y)/r = k/r) ∧
      (∃ r, r0 < r ∧ r < R ∧
        (∫ t in (0 : ℝ)..(2*Real.pi),
          (f (circleX r t) (circleY r t)*deriv (circleX r) t +
           g (circleX r t) (circleY r t)*deriv (circleY r) t)) ≠ 0) := by
  refine ⟨ux c k, uy c k, pressure rho c k p0, ?_, ?_, ?_⟩
  · intro x y hlo _hhi
    have hs : x^2+y^2 ≠ 0 := ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hr0) hlo)
    have hm := planar_euler rho c k p0 x y hs
    exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
  · intro r x y hr hs
    have hrpos : 0 < r := by rcases hr with h | h <;> rw [h]; exact hr0; linarith
    have hn : x^2+y^2 ≠ 0 := by rw [hs]; exact ne_of_gt (sq_pos_of_pos hrpos)
    have ht := radial_and_tangential_traces c k x y hn
    rw [ht.1, ht.2]
    exact ⟨rfl, rfl⟩
  · refine ⟨(r0+R)/2, by linarith, by linarith, ?_⟩
    exact circulation_nonzero c k ((r0+R)/2) hk (ne_of_gt (by linarith))

-- Consolidation source ev-source-dry002-annular-consolidation-v1, C1-C3.
-- All four fields use the same Cartesian point, including the vertical coordinate.
abbrev Point := ℝ × ℝ × ℝ

def vx3 (c k : ℝ) (q : Point) : ℝ := ux c k q.1 q.2.1
def vy3 (c k : ℝ) (q : Point) : ℝ := uy c k q.1 q.2.1
def vz3 (_q : Point) : ℝ := 0
def p3 (rho c k p0 : ℝ) (q : Point) : ℝ := pressure rho c k p0 q.1 q.2.1

def dx3 (f : Point → ℝ) (q : Point) : ℝ := deriv (fun s => f (s, q.2.1, q.2.2)) q.1
def dy3 (f : Point → ℝ) (q : Point) : ℝ := deriv (fun s => f (q.1, s, q.2.2)) q.2.1
def dz3 (f : Point → ℝ) (q : Point) : ℝ := deriv (fun s => f (q.1, q.2.1, s)) q.2.2

def adv3 (u v w f : Point → ℝ) (q : Point) : ℝ :=
  u q * dx3 f q + v q * dy3 f q + w q * dz3 f q

def StationaryEuler (rho : ℝ) (u v w p : Point → ℝ) (q : Point) : Prop :=
  dx3 u q + dy3 v q + dz3 w q = 0 ∧
  rho * adv3 u v w u q = -dx3 p q ∧
  rho * adv3 u v w v q = -dy3 p q ∧
  rho * adv3 u v w w q = -dz3 p q

theorem fields_smooth (rho c k p0 : ℝ) (q : Point) (hs : q.1^2+q.2.1^2 ≠ 0) :
    ContDiffAt ℝ ⊤ (vx3 c k) q ∧ ContDiffAt ℝ ⊤ (vy3 c k) q ∧
    ContDiffAt ℝ ⊤ vz3 q ∧ ContDiffAt ℝ ⊤ (p3 rho c k p0) q := by
  have hx : ContDiffAt ℝ ⊤ (fun t : Point => t.1) q := contDiffAt_id.fst
  have hy : ContDiffAt ℝ ⊤ (fun t : Point => t.2.1) q := contDiffAt_id.snd.fst
  have hd := (hx.pow 2).add (hy.pow 2)
  refine ⟨?_, ?_, contDiffAt_const, ?_⟩
  · exact ((contDiffAt_const.mul hx).add (contDiffAt_const.mul hy)).div hd hs
  · exact ((contDiffAt_const.mul hx).add (contDiffAt_const.mul hy)).div hd hs
  · exact contDiffAt_const.sub
      (contDiffAt_const.div (contDiffAt_const.mul hd) (mul_ne_zero (by norm_num) hs))

theorem spatial_euler (rho c k p0 : ℝ) (q : Point) (hs : q.1^2+q.2.1^2 ≠ 0) :
    StationaryEuler rho (vx3 c k) (vy3 c k) vz3 (p3 rho c k p0) q := by
  have h := planar_euler rho c k p0 q.1 q.2.1 hs
  simpa [StationaryEuler, adv3, dx3, dy3, dz3, vx3, vy3, vz3, p3, dx, dy, adv]
    using And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (show (0 : ℝ) = 0 from rfl)))

-- A certificate for the SAME smooth 3D fields: local equations, slip walls,
-- cylindrical traces, a circle within the domain, and the signs of suction.
theorem cylindrical_certificate (rho c k p0 r0 R H : ℝ)
    (hr0 : 0 < r0) (hR : r0 < R) (hH : 0 < H) (hc : 0 < c) (hk : k ≠ 0) :
    (∀ q : Point, r0^2 ≤ q.1^2+q.2.1^2 → q.1^2+q.2.1^2 ≤ R^2 →
      0 ≤ q.2.2 → q.2.2 ≤ H →
      (ContDiffAt ℝ ⊤ (vx3 c k) q ∧ ContDiffAt ℝ ⊤ (vy3 c k) q ∧
       ContDiffAt ℝ ⊤ vz3 q ∧ ContDiffAt ℝ ⊤ (p3 rho c k p0) q) ∧
      StationaryEuler rho (vx3 c k) (vy3 c k) vz3 (p3 rho c k p0) q) ∧
    (∀ x y, vz3 (x,y,0) = 0 ∧ vz3 (x,y,H) = 0) ∧
    (∀ r x y z, (r = r0 ∨ r = R) → x^2+y^2 = r^2 →
      (x*vx3 c k (x,y,z)+y*vy3 c k (x,y,z))/r = -c/r ∧
      (-y*vx3 c k (x,y,z)+x*vy3 c k (x,y,z))/r = k/r ∧ vz3 (x,y,z) = 0) ∧
    (∃ r z, r0 < r ∧ r < R ∧ 0 < z ∧ z < H ∧
      (∫ t in (0 : ℝ)..(2*Real.pi),
        (vx3 c k (circleX r t,circleY r t,z)*deriv (circleX r) t +
         vy3 c k (circleX r t,circleY r t,z)*deriv (circleY r) t)) ≠ 0) ∧
    -c/R < 0 ∧ 0 < c/r0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, div_pos hc hr0⟩
  · intro q hlo _hhi _hz0 _hzH
    have hs : q.1^2+q.2.1^2 ≠ 0 := ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hr0) hlo)
    exact ⟨fields_smooth rho c k p0 q hs, spatial_euler rho c k p0 q hs⟩
  · intro x y
    exact ⟨rfl, rfl⟩
  · intro r x y z hr hs
    have hrpos : 0 < r := by rcases hr with h | h <;> rw [h]; exact hr0; linarith
    have hn : x^2+y^2 ≠ 0 := by rw [hs]; exact ne_of_gt (sq_pos_of_pos hrpos)
    have ht := radial_and_tangential_traces c k x y hn
    change (x*ux c k x y+y*uy c k x y)/r = -c/r ∧
      (-y*ux c k x y+x*uy c k x y)/r = k/r ∧ (0 : ℝ) = 0
    rw [ht.1, ht.2]
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨(r0+R)/2, H/2, by linarith, by linarith, by linarith, by linarith, ?_⟩
    exact circulation_nonzero c k ((r0+R)/2) hk (ne_of_gt (by linarith))
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos hc) (by linarith)

end
end EnincaVortex.AnnularAdmission

#print axioms EnincaVortex.AnnularAdmission.rational_derivatives
#print axioms EnincaVortex.AnnularAdmission.pressure_derivatives
#print axioms EnincaVortex.AnnularAdmission.planar_euler
#print axioms EnincaVortex.AnnularAdmission.radial_and_tangential_traces
#print axioms EnincaVortex.AnnularAdmission.vertical_and_wall
#print axioms EnincaVortex.AnnularAdmission.circle_integrand
#print axioms EnincaVortex.AnnularAdmission.circulation_eq
#print axioms EnincaVortex.AnnularAdmission.circulation_nonzero
#print axioms EnincaVortex.AnnularAdmission.annular_witness

#print axioms EnincaVortex.AnnularAdmission.fields_smooth

#print axioms EnincaVortex.AnnularAdmission.spatial_euler

#print axioms EnincaVortex.AnnularAdmission.cylindrical_certificate
````
