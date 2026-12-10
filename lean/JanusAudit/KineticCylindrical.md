# JanusAudit/KineticCylindrical — source et preuves en Markdown

[Source Lean](KineticCylindrical.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `b5feb69fb31c63c1b7cbfc8442fbc0217366a06ef8a3010bf5460453bdd31c3d`.
- Déclarations de ce fichier dans le catalogue : **12**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `JanusAudit.cyl_radius_path`
- `JanusAudit.cyl_velocity_path`
- `JanusAudit.cyl_characteristic_rates`
- `JanusAudit.cyl_distribution_path`
- `JanusAudit.cyl_general_path`
- `JanusAudit.cyl_cartesian_partials`
- `JanusAudit.cyl_transport_differential`
- `JanusAudit.cyl_transport_from_cartesian`
- `JanusAudit.cyl_fderiv_components`
- `JanusAudit.cyl_transport_partials`
- `JanusAudit.cyl_connection_witness`
- `JanusAudit.cyl_axis_collapse`

## Portée enregistrée

Actual derivative of sqrt(x(t)^2+y(t)^2), assuming derivatives of x,y and positive radicand only. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2\>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

Actual quotient/product derivatives of the radial and azimuthal absolute velocities along arbitrary differentiable Cartesian paths. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2\>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

Derives radial rate p, radial acceleration gR+q^2/R and azimuthal acceleration gphi-p\*q/R from Cartesian x'=u,y'=v,u'=gx,v'=gy at one point. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2\>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

Chain rule for a Frechet-differentiable axisymmetric distribution along a Cartesian characteristic, with the derived moving-frame rates. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2\>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

General chain rule for the cylindrical pullback along any differentiable Cartesian phase path; supplies the actual six partials. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2\>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

All six genuine Cartesian partial derivatives of the cylindrical pullback at an arbitrary off-axis point, with absolute Cartesian velocity fixed in spatial derivatives. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2\>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

Combines the six actual partials using linearity of the differential; the Cartesian transport is defined by deriv, not by the desired cylindrical formula. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2\>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

Cartesian six-partial transport equals the differential applied to (p,w,gR+q^2/R,gphi-p\*q/R,gz); established with affine paths and uniqueness of derivatives. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2\>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

Expansion of an arbitrary five-dimensional real Frechet derivative into five actual coordinate partial derivatives; no off-axis condition needed for this linear-calculus helper. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2\>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

Main off-axis axisymmetric transport formula p\*partial\_R F+w\*partial\_z F+(gR+q^2/R)\*partial\_p F+(gphi-p\*q/R)\*partial\_q F+gz\*partial\_w F, derived from actual Cartesian derivatives. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2\>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

Exact signed coordinate probe F=q at (x,y,z,u,v,w)=(1,0,0,1,1,0), g=0, has Cartesian transport -1. Non-vacuity and moving-frame witness; F is not asserted to be a nonnegative integrable density. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2\>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

At x=y=0, the totalized cylindrical map identifies two distinct transverse velocities for every z,w. Coordinate information loss only, no physical singularity inference. Real coordinates, R=sqrt(x^2+y^2); transport results assume x^2+y^2\>0 and Frechet differentiability of F at the cylindrical state. Absolute velocities, no explicit azimuthal-position dependence or time derivative. No residual-velocity shift, principal-axis identification, Poisson closure, stationarity, axis extension, physical singularity or empirical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Source: src-2025-kinetic, ASS 370:121 (2025), PDF/printed p.2 (8)-(9).
Off-axis cylindrical absolute velocities, not the principal residual velocities
of (75)-(77). A differential prerequisite for transport, not a Vlasov solution.
The Cartesian paths below are genuine differentiable functions. -/
namespace JanusAudit
noncomputable section

def cylRadius (x y : ℝ) : ℝ := Real.sqrt (x^2 + y^2)
def cylRadial (x y u v : ℝ) : ℝ := (x*u+y*v)/cylRadius x y
def cylAzimuthal (x y u v : ℝ) : ℝ := (-y*u+x*v)/cylRadius x y

/-- Differentiation of the radius; no derivative formula is a premise. -/
theorem cyl_radius_path {x y : ℝ → ℝ} {t dx dy : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t)
    (h : 0 < (x t)^2 + (y t)^2) :
    HasDerivAt (fun s => cylRadius (x s) (y s))
      ((x t*dx+y t*dy)/cylRadius (x t) (y t)) t := by
  have hd := ((hx.pow 2).add (hy.pow 2)).sqrt (ne_of_gt h)
  convert hd using 1
  simp only [cylRadius]
  ring

/-- Spatial dependence of both moving velocity components along arbitrary paths. -/
theorem cyl_velocity_path {x y u v : ℝ → ℝ} {t dx dy du dv : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t)
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (h : 0 < (x t)^2 + (y t)^2) :
    HasDerivAt (fun s => cylRadial (x s) (y s) (u s) (v s))
      (((dx*u t+x t*du+dy*v t+y t*dv)*cylRadius (x t) (y t)
        -(x t*u t+y t*v t)*((x t*dx+y t*dy)/cylRadius (x t) (y t)))
        /(cylRadius (x t) (y t))^2) t ∧
    HasDerivAt (fun s => cylAzimuthal (x s) (y s) (u s) (v s))
      (((-dy*u t-y t*du+dx*v t+x t*dv)*cylRadius (x t) (y t)
        -(-y t*u t+x t*v t)*((x t*dx+y t*dy)/cylRadius (x t) (y t)))
        /(cylRadius (x t) (y t))^2) t := by
  have hr := cyl_radius_path hx hy h
  have hn : cylRadius (x t) (y t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  constructor
  · convert (((hx.mul hu).add (hy.mul hv)).div hr hn) using 1
    ring
  · convert (((hy.neg.mul hu).add (hx.mul hv)).div hr hn) using 1
    ring

/-- Cartesian characteristic velocities produce the centrifugal and connection terms.
The hypotheses specify only Cartesian first derivatives, not a cylindrical equation. -/
theorem cyl_characteristic_rates {x y u v : ℝ → ℝ} {t gx gy : ℝ}
    (hx : HasDerivAt x (u t) t) (hy : HasDerivAt y (v t) t)
    (hu : HasDerivAt u gx t) (hv : HasDerivAt v gy t)
    (h : 0 < (x t)^2 + (y t)^2) :
    HasDerivAt (fun s => cylRadius (x s) (y s))
      (cylRadial (x t) (y t) (u t) (v t)) t ∧
    HasDerivAt (fun s => cylRadial (x s) (y s) (u s) (v s))
      (cylRadial (x t) (y t) gx gy +
        (cylAzimuthal (x t) (y t) (u t) (v t))^2/cylRadius (x t) (y t)) t ∧
    HasDerivAt (fun s => cylAzimuthal (x s) (y s) (u s) (v s))
      (cylAzimuthal (x t) (y t) gx gy -
        cylRadial (x t) (y t) (u t) (v t)*
        cylAzimuthal (x t) (y t) (u t) (v t)/cylRadius (x t) (y t)) t := by
  obtain ⟨hp,hq⟩ := cyl_velocity_path hx hy hu hv h
  have hr : cylRadius (x t) (y t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have hs : (cylRadius (x t) (y t))^2 = (x t)^2+(y t)^2 :=
    Real.sq_sqrt (le_of_lt h)
  refine ⟨cyl_radius_path hx hy h, ?_, ?_⟩
  · convert hp using 1
    dsimp [cylRadial, cylAzimuthal]
    generalize _hR : cylRadius (x t) (y t) = R at *
    field_simp [hr]
    nlinarith [congrArg (fun a : ℝ => a * ((u t)^2 + (v t)^2) * R^4) hs]
  · convert hq using 1
    dsimp [cylRadial, cylAzimuthal]
    field_simp [hr]
    ring

/-- Axisymmetric phase coordinates; the azimuthal position is deliberately absent. -/
def cylState (x y z u v w : ℝ) : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) :=
  (cylRadius x y, (z, (cylRadial x y u v, (cylAzimuthal x y u v, w))))

/-- Chain rule along genuine Cartesian characteristics for any differentiable
axisymmetric distribution. This does not assume stationarity or field equations. -/
theorem cyl_distribution_path {x y z u v w : ℝ → ℝ} {t gx gy gz : ℝ}
    (hx : HasDerivAt x (u t) t) (hy : HasDerivAt y (v t) t)
    (hz : HasDerivAt z (w t) t)
    (hu : HasDerivAt u gx t) (hv : HasDerivAt v gy t)
    (hw : HasDerivAt w gz t) (h : 0 < (x t)^2 + (y t)^2)
    (F : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ)
    (D : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) →L[ℝ] ℝ)
    (hF : HasFDerivAt F D (cylState (x t) (y t) (z t) (u t) (v t) (w t))) :
    HasDerivAt (fun s => F (cylState (x s) (y s) (z s) (u s) (v s) (w s)))
      (D (cylRadial (x t) (y t) (u t) (v t),
        (w t, (cylRadial (x t) (y t) gx gy +
          (cylAzimuthal (x t) (y t) (u t) (v t))^2/cylRadius (x t) (y t),
          (cylAzimuthal (x t) (y t) gx gy -
            cylRadial (x t) (y t) (u t) (v t)*
            cylAzimuthal (x t) (y t) (u t) (v t)/cylRadius (x t) (y t), gz))))) t := by
  obtain ⟨hr,hp,hq⟩ := cyl_characteristic_rates hx hy hu hv h
  exact hF.comp_hasDerivAt t (hr.prod (hz.prod (hp.prod (hq.prod hw))))

/-- Differential of the cylindrical state in an arbitrary Cartesian direction. -/
def cylRate (x y u v dx dy dz du dv dw : ℝ) : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) :=
  let R := cylRadius x y
  ((x*dx+y*dy)/R, (dz,
    (((dx*u+x*du+dy*v+y*dv)*R-(x*u+y*v)*((x*dx+y*dy)/R))/R^2,
    (((-dy*u-y*du+dx*v+x*dv)*R-(-y*u+x*v)*((x*dx+y*dy)/R))/R^2, dw))))

/-- General chain rule used to calculate, rather than assume, the six partials. -/
theorem cyl_general_path {x y z u v w : ℝ → ℝ} {t dx dy dz du dv dw : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t)
    (hz : HasDerivAt z dz t) (hu : HasDerivAt u du t)
    (hv : HasDerivAt v dv t) (hw : HasDerivAt w dw t)
    (h : 0 < (x t)^2 + (y t)^2)
    (F : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ)
    (D : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) →L[ℝ] ℝ)
    (hF : HasFDerivAt F D (cylState (x t) (y t) (z t) (u t) (v t) (w t))) :
    HasDerivAt (fun s => F (cylState (x s) (y s) (z s) (u s) (v s) (w s)))
      (D (cylRate (x t) (y t) (u t) (v t) dx dy dz du dv dw)) t := by
  obtain ⟨hp,hq⟩ := cyl_velocity_path hx hy hu hv h
  exact hF.comp_hasDerivAt t
    ((cyl_radius_path hx hy h).prod (hz.prod (hp.prod (hq.prod hw))))

/-- The pullback uses absolute Cartesian velocities. -/
def cylPullback (F : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ)
    (x y z u v w : ℝ) : ℝ := F (cylState x y z u v w)

/-- Actual six Cartesian partial derivatives at an arbitrary off-axis point. -/
theorem cyl_cartesian_partials (x y z u v w : ℝ) (h : 0 < x^2+y^2)
    (F : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ)
    (D : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) →L[ℝ] ℝ)
    (hF : HasFDerivAt F D (cylState x y z u v w)) :
    deriv (fun s => cylPullback F s y z u v w) x = D (cylRate x y u v 1 0 0 0 0 0) ∧
    deriv (fun s => cylPullback F x s z u v w) y = D (cylRate x y u v 0 1 0 0 0 0) ∧
    deriv (fun s => cylPullback F x y s u v w) z = D (cylRate x y u v 0 0 1 0 0 0) ∧
    deriv (fun s => cylPullback F x y z s v w) u = D (cylRate x y u v 0 0 0 1 0 0) ∧
    deriv (fun s => cylPullback F x y z u s w) v = D (cylRate x y u v 0 0 0 0 1 0) ∧
    deriv (fun s => cylPullback F x y z u v s) w = D (cylRate x y u v 0 0 0 0 0 1) := by
  exact ⟨(cyl_general_path (hasDerivAt_id x) (hasDerivAt_const x y)
      (hasDerivAt_const x z) (hasDerivAt_const x u) (hasDerivAt_const x v)
      (hasDerivAt_const x w) h F D hF).deriv,
    (cyl_general_path (hasDerivAt_const y x) (hasDerivAt_id y)
      (hasDerivAt_const y z) (hasDerivAt_const y u) (hasDerivAt_const y v)
      (hasDerivAt_const y w) h F D hF).deriv,
    (cyl_general_path (hasDerivAt_const z x) (hasDerivAt_const z y)
      (hasDerivAt_id z) (hasDerivAt_const z u) (hasDerivAt_const z v)
      (hasDerivAt_const z w) h F D hF).deriv,
    (cyl_general_path (hasDerivAt_const u x) (hasDerivAt_const u y)
      (hasDerivAt_const u z) (hasDerivAt_id u) (hasDerivAt_const u v)
      (hasDerivAt_const u w) h F D hF).deriv,
    (cyl_general_path (hasDerivAt_const v x) (hasDerivAt_const v y)
      (hasDerivAt_const v z) (hasDerivAt_const v u) (hasDerivAt_id v)
      (hasDerivAt_const v w) h F D hF).deriv,
    (cyl_general_path (hasDerivAt_const w x) (hasDerivAt_const w y)
      (hasDerivAt_const w z) (hasDerivAt_const w u) (hasDerivAt_const w v)
      (hasDerivAt_id w) h F D hF).deriv⟩

/-- Spatial/velocity part of (8), using genuine partial derivatives; g=-grad Ψ. -/
def cylCartesianTransport (F : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ)
    (x y z u v w gx gy gz : ℝ) : ℝ :=
  u * deriv (fun s => cylPullback F s y z u v w) x +
  v * deriv (fun s => cylPullback F x s z u v w) y +
  w * deriv (fun s => cylPullback F x y s u v w) z +
  gx * deriv (fun s => cylPullback F x y z s v w) u +
  gy * deriv (fun s => cylPullback F x y z u s w) v +
  gz * deriv (fun s => cylPullback F x y z u v s) w

/-- Linearity of the actual differential, applied to the six Cartesian partials. -/
theorem cyl_transport_differential (x y z u v w gx gy gz : ℝ) (h : 0 < x^2+y^2)
    (F : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ)
    (D : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) →L[ℝ] ℝ)
    (hF : HasFDerivAt F D (cylState x y z u v w)) :
    cylCartesianTransport F x y z u v w gx gy gz =
      D (cylRate x y u v u v w gx gy gz) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := cyl_cartesian_partials x y z u v w h F D hF
  unfold cylCartesianTransport
  rw [h1,h2,h3,h4,h5,h6]
  change u • D _ + v • D _ + w • D _ + gx • D _ + gy • D _ + gz • D _ = _
  rw [← map_smul D, ← map_smul D, ← map_smul D, ← map_smul D,
    ← map_smul D, ← map_smul D, ← map_add, ← map_add, ← map_add, ← map_add, ← map_add]
  congr 1
  ext <;> simp only [cylRate, Prod.smul_mk, Prod.fst_add, Prod.snd_add,
    Prod.fst, Prod.snd, smul_eq_mul] <;> ring

/-- Off-axis transport from actual Cartesian partials to cylindrical rates.
No characteristic solution, force regularity or vanishing transport is assumed. -/
theorem cyl_transport_from_cartesian (x y z u v w gx gy gz : ℝ)
    (h : 0 < x^2+y^2)
    (F : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ)
    (D : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) →L[ℝ] ℝ)
    (hF : HasFDerivAt F D (cylState x y z u v w)) :
    cylCartesianTransport F x y z u v w gx gy gz =
      D (cylRadial x y u v, (w,
        (cylRadial x y gx gy + (cylAzimuthal x y u v)^2/cylRadius x y,
        (cylAzimuthal x y gx gy -
          cylRadial x y u v*cylAzimuthal x y u v/cylRadius x y, gz)))) := by
  have ha (a b : ℝ) : HasDerivAt (fun s : ℝ => a+s*b) b 0 := by
    simpa using (hasDerivAt_const 0 a).add ((hasDerivAt_id 0).mul_const b)
  have hd := cyl_general_path (ha x u) (ha y v) (ha z w)
    (ha u gx) (ha v gy) (ha w gz) (by simpa using h) F D (by simpa using hF)
  have hc := cyl_distribution_path
    (x := fun s => x+s*u) (y := fun s => y+s*v) (z := fun s => z+s*w)
    (u := fun s => u+s*gx) (v := fun s => v+s*gy) (w := fun s => w+s*gz)
    (t := 0) (gx := gx) (gy := gy) (gz := gz)
    (by simpa using ha x u) (by simpa using ha y v) (by simpa using ha z w)
    (ha u gx) (ha v gy) (ha w gz) (by simpa using h) F D (by simpa using hF)
  rw [cyl_transport_differential x y z u v w gx gy gz h F D hF]
  simpa using hd.unique hc

/-- Expansion of a genuine Frechet derivative into five genuine partial derivatives. -/
theorem cyl_fderiv_components (r z p q w a b c d e : ℝ)
    (F : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ)
    (D : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) →L[ℝ] ℝ)
    (hF : HasFDerivAt F D (r, (z, (p, (q, w))))) :
    D (a, (b, (c, (d, e)))) =
      a * deriv (fun s => F (s, (z, (p, (q, w))))) r +
      b * deriv (fun s => F (r, (s, (p, (q, w))))) z +
      c * deriv (fun s => F (r, (z, (s, (q, w))))) p +
      d * deriv (fun s => F (r, (z, (p, (s, w))))) q +
      e * deriv (fun s => F (r, (z, (p, (q, s))))) w := by
  have h1 := (hF.comp_hasDerivAt r ((hasDerivAt_id r).prod
    (hasDerivAt_const r (z, (p, (q, w)))))).deriv
  have h2 := (hF.comp_hasDerivAt z ((hasDerivAt_const z r).prod
    ((hasDerivAt_id z).prod (hasDerivAt_const z (p, (q, w)))))).deriv
  have h3 := (hF.comp_hasDerivAt p ((hasDerivAt_const p r).prod
    ((hasDerivAt_const p z).prod ((hasDerivAt_id p).prod
      (hasDerivAt_const p (q, w)))))).deriv
  have h4 := (hF.comp_hasDerivAt q ((hasDerivAt_const q r).prod
    ((hasDerivAt_const q z).prod ((hasDerivAt_const q p).prod
      ((hasDerivAt_id q).prod (hasDerivAt_const q w)))))).deriv
  have h5 := (hF.comp_hasDerivAt w ((hasDerivAt_const w r).prod
    ((hasDerivAt_const w z).prod ((hasDerivAt_const w p).prod
      ((hasDerivAt_const w q).prod (hasDerivAt_id w)))))).deriv
  simp only [Function.comp_def, id_eq] at h1 h2 h3 h4 h5
  rw [h1,h2,h3,h4,h5]
  have hv : (a, (b, (c, (d, e)))) =
      a • (1, (0, (0, (0, 0)))) + b • (0, (1, (0, (0, 0)))) +
      c • (0, (0, (1, (0, 0)))) + d • (0, (0, (0, (1, 0)))) +
      e • (0, (0, (0, (0, 1)))) := by ext <;> simp
  rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, Prod.zero_eq_mk]

/-- The axisymmetric cylindrical transport operator, derived from (8)'s Cartesian
partials. Coefficients include both terms from the spatially moving frame. -/
theorem cyl_transport_partials (x y z u v w gx gy gz : ℝ) (h : 0 < x^2+y^2)
    (F : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ)
    (D : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) →L[ℝ] ℝ)
    (hF : HasFDerivAt F D (cylState x y z u v w)) :
    let R := cylRadius x y
    let p := cylRadial x y u v
    let q := cylAzimuthal x y u v
    cylCartesianTransport F x y z u v w gx gy gz =
      p * deriv (fun s => F (s, (z, (p, (q, w))))) R +
      w * deriv (fun s => F (R, (s, (p, (q, w))))) z +
      (cylRadial x y gx gy + q^2/R) *
        deriv (fun s => F (R, (z, (s, (q, w))))) p +
      (cylAzimuthal x y gx gy - p*q/R) *
        deriv (fun s => F (R, (z, (p, (s, w))))) q +
      gz * deriv (fun s => F (R, (z, (p, (q, s))))) w := by
  dsimp only
  rw [cyl_transport_from_cartesian x y z u v w gx gy gz h F D hF]
  exact cyl_fderiv_components _ _ _ _ _ _ _ _ _ _ F D hF

/-- Non-vacuous free-transport witness: the azimuthal coordinate is not constant
along Cartesian straight-line motion. The connection term equals -1 here. -/
theorem cyl_connection_witness :
    cylCartesianTransport (fun s => s.2.2.2.1) 1 0 0 1 1 0 0 0 0 = -1 := by
  have hf : DifferentiableAt ℝ
      (fun s : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) => s.2.2.2.1)
      (cylState 1 0 0 1 1 0) := differentiableAt_id.snd.snd.snd.fst
  have ht := cyl_transport_partials 1 0 0 1 1 0 0 0 0 (by norm_num)
    _ _ hf.hasFDerivAt
  simpa [cylRadius, cylRadial, cylAzimuthal] using ht

/-- The totalized formula loses transverse velocity information on the axis.
This is a coordinate failure, not a proof of a physical singularity. -/
theorem cyl_axis_collapse (z w : ℝ) :
    cylState 0 0 z 0 0 w = cylState 0 0 z 1 0 w := by
  simp [cylState, cylRadius, cylRadial, cylAzimuthal]

end
end JanusAudit
````
