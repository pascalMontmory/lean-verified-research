# JanusAudit/KineticLocal — source et preuves en Markdown

[Source Lean](KineticLocal.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `c1a2683ac7a84f3c13549ad7caf67be3c102cf363a31fb59316b4a4a2a4544ca`.
- Déclarations de ce fichier dans le catalogue : **7**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.kinetic_omega_path`
- `JanusAudit.kinetic_log_path`
- `JanusAudit.kinetic_partials`
- `JanusAudit.kinetic_transport_polynomial`
- `JanusAudit.kinetic_four_velocity_certificate`
- `JanusAudit.kinetic_density_transport`
- `JanusAudit.kinetic_density_nonstationary`

## Portée enregistrée

Actual derivative of omega=2/sqrt(2D) along any differentiable spatial path through (1,0,0): omega\_prime=-x\_prime/2. D=1+x^2+y^2+3\*z^2/2; no derivative of omega assumed. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

Full path derivative of the literal quadratic residual-velocity ansatz after substitution C=(u+omega\*y,v-omega\*x,w). Assumes only HasDerivAt of the seven input paths and position (1,0,0); obtains all spatial and velocity coefficients by chain/product rules. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

Six actual Cartesian partial derivatives of log f at position (1,0,0), for arbitrary real velocities. beta has three coordinate HasDerivAt hypotheses only; no axisymmetry or C1 premise is needed for this stronger pointwise statement. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

Actual six-partial transport P equals 2\*u\*v+(beta\_x-2\*gx-4)\*u+(beta\_y-4\*gy)\*v+(beta\_z-5\*gz)\*w+4\*gy. Constant local force values independent of velocity. The polynomial is proved from derivatives, never assumed or used to define transport. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

Derived mixed finite difference P(1,1,0)-P(1,0,0)-P(0,1,0)+P(0,0,0)=2, for all amplitude gradients and velocity-independent local forces. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

Actual transport of f=exp(log f) equals exp(log f) times actual logarithmic transport, proved via the six exponential chain rules. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

At least one of the four explicit velocities (1,1,0),(1,0,0),(0,1,0),(0,0,0) has nonzero stationary transport of f. Exponential positivity excludes zero amplitude. No Vlasov equation is a premise. Reduced-unit witness m=2,kB=T0=1,a=3/2,alpha=1/2,omega0=2. Local obstruction to this exact published family only. No global Vlasov-Poisson solution, integrability, stability, cylindrical derivation, or empirical Janus conclusion. Candidate pending fresh full compilation and two independent final reviews.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Local witness derived from src-2025-kinetic, ASS 370:121 (2025),
p.2 (9), p.5 (48), p.6 (74), p.10 (125)-(126).
m=2, kB=T0=1, a=3/2, alpha=1/2, omega0=2. Cartesian absolute
velocities are held fixed in spatial derivatives. No Vlasov premise.
Only this witness is tested; no Poisson or empirical conclusion. -/
namespace JanusAudit

noncomputable def kineticOmega (x y z : ℝ) : ℝ :=
  2 / Real.sqrt (2 * (1 + x^2 + y^2 + (3/2:ℝ)*z^2))

noncomputable def kineticLog (b x y z u v w : ℝ) : ℝ :=
  let o := kineticOmega x y z
  b - (1 + (3/2:ℝ)*(x^2+y^2+z^2)) * ((u+o*y)^2+(v-o*x)^2+w^2)
    + (3/2:ℝ)*((u+o*y)*x+(v-o*x)*y+w*z)^2
    + (1/2:ℝ)*(-(u+o*y)*y+(v-o*x)*x)^2

/-- Genuine derivative of the printed rotation profile along any differentiable path. -/
theorem kinetic_omega_path {x y z : ℝ → ℝ} {t dx dy dz : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) (hz : HasDerivAt z dz t)
    (hx0 : x t = 1) (hy0 : y t = 0) (hz0 : z t = 0) :
    HasDerivAt (fun s => kineticOmega (x s) (y s) (z s)) (-dx/2) t := by
  have hs : Real.sqrt (4:ℝ) = 2 := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd := (((((hasDerivAt_const t (1:ℝ)).add (hx.pow 2)).add
    (hy.pow 2)).add ((hz.pow 2).const_mul (3/2:ℝ))).const_mul 2)
  have he := hd.sqrt (by simp [hx0, hy0, hz0])
  have hf := (hasDerivAt_const t (2:ℝ)).div he (by simp [hx0, hy0, hz0, hs])
  have harg : 2 * (1 + x t^2 + y t^2 + (3/2:ℝ)*z t^2) = 4 := by
    norm_num [hx0, hy0, hz0]
  rw [harg, hs] at hf
  convert hf using 1
  simp [kineticOmega, hx0, hy0, hz0]
  ring

/-- Full differential along paths, derived by product and chain rules from the ansatz. -/
theorem kinetic_log_path {b x y z u v w : ℝ → ℝ}
    {t db dx dy dz du dv dw : ℝ}
    (hb : HasDerivAt b db t) (hx : HasDerivAt x dx t)
    (hy : HasDerivAt y dy t) (hz : HasDerivAt z dz t)
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) (hw : HasDerivAt w dw t)
    (hx0 : x t = 1) (hy0 : y t = 0) (hz0 : z t = 0) :
    HasDerivAt (fun s => kineticLog (b s) (x s) (y s) (z s) (u s) (v s) (w s))
      (db + dx*(-2*(v t)^2-3*(w t)^2+6*v t-4)
        + dy*(2*u t*v t-4*u t) + dz*(3*u t*w t)
        - 2*u t*du + (-4*v t+4)*dv - 5*w t*dw) t := by
  have ho := kinetic_omega_path hx hy hz hx0 hy0 hz0
  have hs : Real.sqrt (4:ℝ) = 2 := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ho0 : kineticOmega (x t) (y t) (z t) = 1 := by
    norm_num [kineticOmega, hx0, hy0, hz0, hs]
  have ho1 : kineticOmega 1 0 0 = 1 := by norm_num [kineticOmega, hs]
  have hc := hu.add (ho.mul hy)
  have hd := hv.sub (ho.mul hx)
  have ha := (hasDerivAt_const t (1:ℝ)).add
    ((((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)).const_mul (3/2:ℝ))
  have hn := ((hc.pow 2).add (hd.pow 2)).add (hw.pow 2)
  have hr := ((hc.mul hx).add (hd.mul hy)).add (hw.mul hz)
  have hl := ((hc.neg).mul hy).add (hd.mul hx)
  have h := ((hb.sub (ha.mul hn)).add ((hr.pow 2).const_mul (3/2:ℝ))).add
    ((hl.pow 2).const_mul (1/2:ℝ))
  convert h using 1
  simp only [kineticLog, ho0, hx0, hy0, hz0, ho1]
  ring

noncomputable def kineticField (b : ℝ → ℝ → ℝ → ℝ)
    (x y z u v w : ℝ) : ℝ := kineticLog (b x y z) x y z u v w

/-- Transport defined with actual six Cartesian partial derivatives at (1,0,0). -/
noncomputable def kineticTransport (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (gx gy gz u v w : ℝ) : ℝ :=
  u * deriv (fun x => F x 0 0 u v w) 1
    + v * deriv (fun y => F 1 y 0 u v w) 0
    + w * deriv (fun z => F 1 0 z u v w) 0
    + gx * deriv (fun s => F 1 0 0 s v w) u
    + gy * deriv (fun s => F 1 0 0 u s w) v
    + gz * deriv (fun s => F 1 0 0 u v s) w

/-- All six partial derivatives, with no residual-polynomial hypothesis. -/
theorem kinetic_partials (b : ℝ → ℝ → ℝ → ℝ) (bx by_ bz u v w : ℝ)
    (hb : HasDerivAt (fun x => b x 0 0) bx 1)
    (hc : HasDerivAt (fun y => b 1 y 0) by_ 0)
    (hd : HasDerivAt (fun z => b 1 0 z) bz 0) :
    HasDerivAt (fun x => kineticField b x 0 0 u v w) (bx-2*v^2-3*w^2+6*v-4) 1 ∧
    HasDerivAt (fun y => kineticField b 1 y 0 u v w) (by_+2*u*v-4*u) 0 ∧
    HasDerivAt (fun z => kineticField b 1 0 z u v w) (bz+3*u*w) 0 ∧
    HasDerivAt (fun s => kineticField b 1 0 0 s v w) (-2*u) u ∧
    HasDerivAt (fun s => kineticField b 1 0 0 u s w) (-4*v+4) v ∧
    HasDerivAt (fun s => kineticField b 1 0 0 u v s) (-5*w) w := by
  have h0 := kinetic_log_path hb (hasDerivAt_id 1) (hasDerivAt_const 1 (0:ℝ)) (hasDerivAt_const 1 (0:ℝ)) (hasDerivAt_const 1 u) (hasDerivAt_const 1 v) (hasDerivAt_const 1 w) rfl rfl rfl
  have h1 := kinetic_log_path hc (hasDerivAt_const 0 (1:ℝ)) (hasDerivAt_id 0) (hasDerivAt_const 0 (0:ℝ)) (hasDerivAt_const 0 u) (hasDerivAt_const 0 v) (hasDerivAt_const 0 w) rfl rfl rfl
  have h2 := kinetic_log_path hd (hasDerivAt_const 0 (1:ℝ)) (hasDerivAt_const 0 (0:ℝ)) (hasDerivAt_id 0) (hasDerivAt_const 0 u) (hasDerivAt_const 0 v) (hasDerivAt_const 0 w) rfl rfl rfl
  have h3 := kinetic_log_path (hasDerivAt_const u (b 1 0 0)) (hasDerivAt_const u (1:ℝ)) (hasDerivAt_const u (0:ℝ)) (hasDerivAt_const u (0:ℝ)) (hasDerivAt_id u) (hasDerivAt_const u v) (hasDerivAt_const u w) rfl rfl rfl
  have h4 := kinetic_log_path (hasDerivAt_const v (b 1 0 0)) (hasDerivAt_const v (1:ℝ)) (hasDerivAt_const v (0:ℝ)) (hasDerivAt_const v (0:ℝ)) (hasDerivAt_const v u) (hasDerivAt_id v) (hasDerivAt_const v w) rfl rfl rfl
  have h5 := kinetic_log_path (hasDerivAt_const w (b 1 0 0)) (hasDerivAt_const w (1:ℝ)) (hasDerivAt_const w (0:ℝ)) (hasDerivAt_const w (0:ℝ)) (hasDerivAt_const w u) (hasDerivAt_const w v) (hasDerivAt_id w) rfl rfl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert h0 using 1
    simp [kineticField]
    ring
  · convert h1 using 1
    simp [kineticField]
    ring
  · simpa [kineticField] using h2
  · simpa [kineticField] using h3
  · simpa [kineticField] using h4
  · simpa [kineticField] using h5

theorem kinetic_transport_polynomial (b : ℝ → ℝ → ℝ → ℝ) (bx by_ bz gx gy gz u v w : ℝ)
    (hb : HasDerivAt (fun x => b x 0 0) bx 1)
    (hc : HasDerivAt (fun y => b 1 y 0) by_ 0)
    (hd : HasDerivAt (fun z => b 1 0 z) bz 0) :
    kineticTransport (kineticField b) gx gy gz u v w =
      2*u*v+(bx-2*gx-4)*u+(by_-4*gy)*v+(bz-5*gz)*w+4*gy := by
  rcases kinetic_partials b bx by_ bz u v w hb hc hd with ⟨h1,h2,h3,h4,h5,h6⟩
  unfold kineticTransport
  rw [h1.deriv, h2.deriv, h3.deriv, h4.deriv, h5.deriv, h6.deriv]
  ring

/-- Mixed finite difference of the derived transport, valid for arbitrary amplitude gradients. -/
theorem kinetic_four_velocity_certificate (b : ℝ → ℝ → ℝ → ℝ) (bx by_ bz gx gy gz : ℝ)
    (hb : HasDerivAt (fun x => b x 0 0) bx 1)
    (hc : HasDerivAt (fun y => b 1 y 0) by_ 0)
    (hd : HasDerivAt (fun z => b 1 0 z) bz 0) :
    kineticTransport (kineticField b) gx gy gz 1 1 0
      - kineticTransport (kineticField b) gx gy gz 1 0 0
      - kineticTransport (kineticField b) gx gy gz 0 1 0
      + kineticTransport (kineticField b) gx gy gz 0 0 0 = 2 := by
  rw [kinetic_transport_polynomial b bx by_ bz gx gy gz 1 1 0 hb hc hd,
    kinetic_transport_polynomial b bx by_ bz gx gy gz 1 0 0 hb hc hd,
    kinetic_transport_polynomial b bx by_ bz gx gy gz 0 1 0 hb hc hd,
    kinetic_transport_polynomial b bx by_ bz gx gy gz 0 0 0 hb hc hd]
  ring

noncomputable def kineticDensity (b : ℝ → ℝ → ℝ → ℝ)
    (x y z u v w : ℝ) : ℝ := Real.exp (kineticField b x y z u v w)

/-- Chain rule connects the actual transport of f to that of its logarithm. -/
theorem kinetic_density_transport (b : ℝ → ℝ → ℝ → ℝ) (bx by_ bz gx gy gz u v w : ℝ)
    (hb : HasDerivAt (fun x => b x 0 0) bx 1)
    (hc : HasDerivAt (fun y => b 1 y 0) by_ 0)
    (hd : HasDerivAt (fun z => b 1 0 z) bz 0) :
    kineticTransport (kineticDensity b) gx gy gz u v w =
      Real.exp (kineticField b 1 0 0 u v w) *
        kineticTransport (kineticField b) gx gy gz u v w := by
  rcases kinetic_partials b bx by_ bz u v w hb hc hd with ⟨h1,h2,h3,h4,h5,h6⟩
  unfold kineticTransport kineticDensity
  rw [h1.exp.deriv, h2.exp.deriv, h3.exp.deriv, h4.exp.deriv, h5.exp.deriv, h6.exp.deriv,
    h1.deriv, h2.deriv, h3.deriv, h4.deriv, h5.deriv, h6.deriv]
  ring

/-- At least one of the four explicit velocities violates stationary transport. -/
theorem kinetic_density_nonstationary (b : ℝ → ℝ → ℝ → ℝ) (bx by_ bz gx gy gz : ℝ)
    (hb : HasDerivAt (fun x => b x 0 0) bx 1)
    (hc : HasDerivAt (fun y => b 1 y 0) by_ 0)
    (hd : HasDerivAt (fun z => b 1 0 z) bz 0) :
    kineticTransport (kineticDensity b) gx gy gz 1 1 0 ≠ 0 ∨
    kineticTransport (kineticDensity b) gx gy gz 1 0 0 ≠ 0 ∨
    kineticTransport (kineticDensity b) gx gy gz 0 1 0 ≠ 0 ∨
    kineticTransport (kineticDensity b) gx gy gz 0 0 0 ≠ 0 := by
  have hz (u v w : ℝ) (h : kineticTransport (kineticDensity b) gx gy gz u v w = 0) :
      kineticTransport (kineticField b) gx gy gz u v w = 0 := by
    rw [kinetic_density_transport b bx by_ bz gx gy gz u v w hb hc hd] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
  by_contra hn
  push_neg at hn
  rcases hn with ⟨h1,h2,h3,h4⟩
  have h := kinetic_four_velocity_certificate b bx by_ bz gx gy gz hb hc hd
  rw [hz 1 1 0 h1, hz 1 0 0 h2, hz 0 1 0 h3, hz 0 0 0 h4] at h
  norm_num at h

end JanusAudit
````
