# JanusAudit/ScalarRadialExchange — source et preuves en Markdown

[Source Lean](ScalarRadialExchange.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `9877309879115dc32fa2fed866fff47945ead2d7ac3e2b47fbbfe8b461087d42`.
- Déclarations de ce fichier dans le catalogue : **14**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `JanusAudit.pc2_lagrangian_value_derivative`
- `JanusAudit.pc2_lagrangian_velocity_derivative`
- `JanusAudit.pc2_lagrangian_metric_derivative`
- `JanusAudit.pc2_measure_ne_zero`
- `JanusAudit.pc2_measure_ratio`
- `JanusAudit.pc2_rest_force_eq`
- `JanusAudit.pc2_momentum_from_lagrangian`
- `JanusAudit.pc2_source_hilbert_diagonal`
- `JanusAudit.pc2_own_euler_eq`
- `JanusAudit.pc2_radial_off_shell`
- `JanusAudit.pc2_radial_exchange`
- `JanusAudit.pc2_radial_conserved_of_decoupled`
- `JanusAudit.pc2_radial_conserved_iff`
- `JanusAudit.pc2_decoupled_inverse_witness`

## Portée enregistrée

Actual value derivative of the specified quadratic own scalar Lagrangian: m\*phi; all real arguments. Audit model only; no global Janus or empirical validation.

Actual radial velocity derivative: -gInvRR\*phiPrime; all real arguments. Audit model only; no global Janus or empirical validation.

Actual inverse radial metric derivative with scalar jet fixed: -phiPrime^2/2; all real arguments. Audit model only; no global Janus or empirical validation.

Reduced static density exp((nu+lambda)/2)\*r^2 is nonzero for r!=0; no endpoint or physical singularity conclusion. Audit model only; no global Janus or empirical validation.

For r!=0, reduced h/g density ratio equals radialVolumeFactor nub lamb nu lam; barred numerator, no assumption of constancy. Audit model only; no global Janus or empirical validation.

Actual phi derivative of the remainder density equals mu\_h\*beta\*psi. Remainder L\_h=-X\_h(psi)/2+n\*psi^2/2+beta\*phi\*psi has no phi derivative. No field or barred metric differentiability required for this partial derivative. Audit model only; no global Janus or empirical validation.

Actual velocity derivative of the own density equals the defined radial canonical momentum, with fields and metric values held fixed. Audit model only; no global Janus or empirical validation.

Componentwise Hilbert rule (84) evaluated for a radial jet gives the anisotropic mixed source diag(K+V,-K+V,K+V,K+V); computed metric derivative, not a general functional variation theorem. Audit model only; no global Janus or empirical validation.

Explicit reduced Euler operator mu\_g\*\[m\*phi-exp(-lambda)\*(phiSecond+((nuPrime-lambdaPrime)/2+2/r)\*phiPrime)\]. HasDerivAt nu,lambda,phi and deriv phi at r; r!=0. No conservation premise. Audit model only; no global Janus or empirical validation.

Full positive coordinate radial divergence from staticConnection equals the computed scalar Euler residual times phiPrime. Pointwise derivatives nu,lambda,phi,deriv phi; r!=0 and sin(theta)!=0. No matter equation assumed. Audit model only; no global Janus or empirical validation.

On the explicit full phi Euler-Lagrange equation (own density Euler + remainder force =0), Div\_g(T)\_r = -q\*beta\*psi\*phiPrime with q=mu\_h/mu\_g. Pointwise derivatives as above, regular spherical chart. The psi and Einstein equations are not needed for this implication and are not solved. Audit model only; no global Janus or empirical validation.

Structural beta=0 removes phi from remainder. The explicit full phi material equation implies radial conservation; no conservation hypothesis and no division by phi,phiPrime or beta. Audit model only; no global Janus or empirical validation.

Under the same full phi material equation and regularity, radial conservation iff beta=0 or psi=0 or phiPrime=0. Positivity of q excludes a zero-volume-ratio branch on the regular chart. Audit model only; no global Janus or empirical validation.

Nonconstant witness phi=1/r,psi=0,m=n=beta=0 on the flat static background: full phi material equation and radial conservation hold for r!=0,sin(theta)!=0. Does not solve the Einstein equations for the nonzero stress. Audit model only; no global Janus or empirical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.StaticDivergence

/-!
PC2-radial, a derived sub-obligation of eq-2024-separate-conservation.
Source: src-2024-epjc, doc-0771c7ed1ee7, EPJC 84:1226 (2024),
PDF/printed pp.14-17 (80),(84),(94),(97)-(102), p.19 (110a-b).
SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
The two polynomial scalar Lagrangians below are AUDIT MODELS, not printed
Janus matter. Independent fields phi, psi are varied before evaluation.
Only the positive radial component is proved. The pointwise reduced
Euler-Lagrange equation is a material premise, not a conservation premise.
No variational theorem for a four-dimensional action, Einstein equation,
negative-sector conservation or identification with energy (94) is claimed.
-/
namespace JanusAudit

/-- Restriction of -g^{ab} phi_a phi_b/2 + m phi^2/2 to a radial jet.
The real coefficient m is not asserted to be a physical mass squared. -/
noncomputable def pc2OwnLagrangian (m invR value speed : ℝ) : ℝ :=
  -invR * speed ^ 2 / 2 + m * value ^ 2 / 2

/-- The second scalar has its own kinetic term; beta couples independent fields.
There is no derivative of phi in this remainder. -/
noncomputable def pc2RestLagrangian (n beta invR phi psi speedPsi : ℝ) : ℝ :=
  pc2OwnLagrangian n invR psi speedPsi + beta * phi * psi

/-- Static volume density after removing the common angular factor |sin theta|.
Its relation to the full density is used only on the regular spherical chart. -/
noncomputable def pc2Measure (nu lam : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp ((nu r + lam r) / 2) * r ^ 2

/-- Radial canonical momentum, computed below from the velocity derivative. -/
noncomputable def pc2Momentum (nu lam phi : ℝ → ℝ) (r : ℝ) : ℝ :=
  pc2Measure nu lam r * Real.exp (-lam r) * deriv phi r

/-- Actual value derivative minus radial derivative of the canonical momentum. -/
noncomputable def pc2OwnEuler (nu lam phi : ℝ → ℝ) (m r : ℝ) : ℝ :=
  deriv (fun z => pc2Measure nu lam r *
    pc2OwnLagrangian m (-Real.exp (-lam r)) z (deriv phi r)) (phi r) -
  deriv (pc2Momentum nu lam phi) r

/-- Variation of the remainder with respect to phi, holding psi and h fixed. -/
noncomputable def pc2RestForce (nub lamb phi psi : ℝ → ℝ) (n beta r : ℝ) : ℝ :=
  deriv (fun z => pc2Measure nub lamb r *
    pc2RestLagrangian n beta (-Real.exp (-lamb r)) z (psi r) (deriv psi r)) (phi r)

noncomputable def pc2Energy (lam phi : ℝ → ℝ) (m r : ℝ) : ℝ :=
  Real.exp (-lam r) * deriv phi r ^ 2 / 2 + m * phi r ^ 2 / 2

noncomputable def pc2Pressure (lam phi : ℝ → ℝ) (m r : ℝ) : ℝ :=
  Real.exp (-lam r) * deriv phi r ^ 2 / 2 - m * phi r ^ 2 / 2

/-- Hilbert mixed source: diag(K+V,-K+V,K+V,K+V), generally anisotropic. -/
noncomputable def pc2Source (lam phi : ℝ → ℝ) (m : ℝ) :=
  staticWeightedMixed (fun _ => 1) (pc2Energy lam phi m)
    (pc2Pressure lam phi m) (fun r => -pc2Energy lam phi m r)

theorem pc2_lagrangian_value_derivative (m invR value speed : ℝ) :
    HasDerivAt (fun z => pc2OwnLagrangian m invR z speed) (m * value) value := by
  convert (((hasDerivAt_id value).pow 2).const_mul m).div_const 2 |>.const_add
    (-invR * speed ^ 2 / 2) using 1
  norm_num [pc2OwnLagrangian]
  ring

theorem pc2_lagrangian_velocity_derivative (m invR value speed : ℝ) :
    HasDerivAt (fun z => pc2OwnLagrangian m invR value z) (-invR * speed) speed := by
  convert ((((hasDerivAt_id speed).pow 2).const_mul (-invR)).div_const 2).add_const
    (m * value ^ 2 / 2) using 1
  norm_num [pc2OwnLagrangian]
  ring

theorem pc2_lagrangian_metric_derivative (m invR value speed : ℝ) :
    HasDerivAt (fun z => pc2OwnLagrangian m z value speed) (-speed ^ 2 / 2) invR := by
  convert ((((hasDerivAt_id invR).neg.mul_const (speed ^ 2)).div_const 2).add_const
    (m * value ^ 2 / 2)) using 1
  norm_num [pc2OwnLagrangian]

theorem pc2_measure_ne_zero (nu lam : ℝ → ℝ) (r : ℝ) (hr : r ≠ 0) :
    pc2Measure nu lam r ≠ 0 :=
  mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 hr)

/-- q has barred numerator, unbarred denominator: reverse the arguments of the
existing radialVolumeFactor used for the opposite orientation in (114). -/
theorem pc2_measure_ratio (nu lam nub lamb : ℝ → ℝ) (r : ℝ) (hr : r ≠ 0) :
    pc2Measure nub lamb r / pc2Measure nu lam r =
      radialVolumeFactor nub lamb nu lam r := by
  unfold pc2Measure radialVolumeFactor
  rw [sub_div, Real.exp_sub]
  field_simp [hr]
  ring

theorem pc2_rest_force_eq (nub lamb phi psi : ℝ → ℝ) (n beta r : ℝ) :
    pc2RestForce nub lamb phi psi n beta r =
      pc2Measure nub lamb r * beta * psi r := by
  have h := ((((hasDerivAt_id (phi r)).const_mul beta).mul_const (psi r)).const_add
    (pc2OwnLagrangian n (-Real.exp (-lamb r)) (psi r) (deriv psi r))).const_mul
      (pc2Measure nub lamb r)
  convert h.deriv using 1
  ring

theorem pc2_momentum_from_lagrangian (nu lam phi : ℝ → ℝ) (m r : ℝ) :
    deriv (fun z => pc2Measure nu lam r *
      pc2OwnLagrangian m (-Real.exp (-lam r)) (phi r) z) (deriv phi r) =
      pc2Momentum nu lam phi r := by
  simpa [pc2Momentum, mul_assoc] using
    ((pc2_lagrangian_velocity_derivative m (-Real.exp (-lam r))
      (phi r) (deriv phi r)).const_mul (pc2Measure nu lam r)).deriv

/-- Componentwise Hilbert rule (84) for a radial jet, with the mixed radial
index raised by g^{rr}=-exp(-lambda). The metric derivative is computed,
not an assumed stress or conservation law. Off-diagonal entries are zero
by pc2Source. This is not a general functional variation theorem. -/
theorem pc2_source_hilbert_diagonal (lam phi : ℝ → ℝ) (m : ℝ)
    (p : Fin 4 → ℝ) (i : Fin 4) :
    pc2Source lam phi m p i i =
      pc2OwnLagrangian m (-Real.exp (-lam (p 1))) (phi (p 1)) (deriv phi (p 1)) +
        if i = 1 then -2 * (-Real.exp (-lam (p 1))) *
          deriv (fun z => pc2OwnLagrangian m z (phi (p 1)) (deriv phi (p 1)))
            (-Real.exp (-lam (p 1))) else 0 := by
  rw [(pc2_lagrangian_metric_derivative m (-Real.exp (-lam (p 1)))
    (phi (p 1)) (deriv phi (p 1))).deriv]
  fin_cases i <;>
    simp [pc2Source, staticWeightedMixed, pc2Energy, pc2Pressure, pc2OwnLagrangian]
  ring

/-- Explicit reduced Euler-Lagrange operator; no conservation is assumed. -/
theorem pc2_own_euler_eq (nu lam phi : ℝ → ℝ) (m r dn dl v a : ℝ)
    (hn : HasDerivAt nu dn r) (hl : HasDerivAt lam dl r)
    (hp : HasDerivAt phi v r) (hv : HasDerivAt (deriv phi) a r) (hr : r ≠ 0) :
    pc2OwnEuler nu lam phi m r = pc2Measure nu lam r *
      (m * phi r - Real.exp (-lam r) *
        (a + ((dn - dl) / 2 + 2 / r) * v)) := by
  have hmu := (((hn.add hl).div_const 2).exp).mul ((hasDerivAt_id r).pow 2)
  have hmom := (hmu.mul hl.neg.exp).mul hv
  have hval := (pc2_lagrangian_value_derivative m (-Real.exp (-lam r))
    (phi r) (deriv phi r)).const_mul (pc2Measure nu lam r)
  unfold pc2OwnEuler
  rw [hval.deriv]
  have hm : deriv (pc2Momentum nu lam phi) r = _ := hmom.deriv
  rw [hm, hp.deriv]
  simp only [pc2Measure, Nat.reduceSub, pow_one]
  field_simp [hr]
  ring

/-- PC1-radial from the existing full coordinate covariant divergence. -/
theorem pc2_radial_off_shell (nu lam phi : ℝ → ℝ) (m dn dl v a : ℝ)
    (p : Fin 4 → ℝ)
    (hn : HasDerivAt nu dn (p 1)) (hl : HasDerivAt lam dl (p 1))
    (hp : HasDerivAt phi v (p 1)) (hv : HasDerivAt (deriv phi) a (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) :
    staticMixedDivergence nu lam (pc2Source lam phi m) p 1 =
      (m * phi (p 1) - Real.exp (-lam (p 1)) *
        (a + ((dn - dl) / 2 + 2 / (p 1)) * v)) * v := by
  have hPr := ((hl.neg.exp.mul (hv.pow 2)).div_const 2).sub
    (((hp.pow 2).const_mul m).div_const 2)
  change HasDerivAt (pc2Pressure lam phi m) _ _ at hPr
  unfold pc2Source
  rw [static_weighted_radial_balance nu lam _ _ _ _ p 0 _ hn.differentiableAt
    hl.differentiableAt (hasDerivAt_const _ 1) hPr hr hs]
  rw [hn.deriv, hp.deriv]
  simp only [pc2Pressure, pc2Energy, hp.deriv, Nat.reduceSub, pow_one]
  ring

/-- PC2-radial: the full phi Euler-Lagrange equation retains the h-volume force.
No hypothesis says that either material divergence vanishes. -/
theorem pc2_radial_exchange (nu lam nub lamb phi psi : ℝ → ℝ)
    (m n beta dn dl v a : ℝ) (p : Fin 4 → ℝ)
    (hn : HasDerivAt nu dn (p 1)) (hl : HasDerivAt lam dl (p 1))
    (hp : HasDerivAt phi v (p 1)) (hv : HasDerivAt (deriv phi) a (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hEL : pc2OwnEuler nu lam phi m (p 1) +
      pc2RestForce nub lamb phi psi n beta (p 1) = 0) :
    staticMixedDivergence nu lam (pc2Source lam phi m) p 1 =
      -(radialVolumeFactor nub lamb nu lam (p 1) * beta * psi (p 1) * v) := by
  rw [pc2_own_euler_eq nu lam phi m (p 1) dn dl v a hn hl hp hv hr,
    pc2_rest_force_eq] at hEL
  rw [pc2_radial_off_shell nu lam phi m dn dl v a p hn hl hp hv hr hs,
    ← pc2_measure_ratio nu lam nub lamb (p 1) hr]
  have hmu := pc2_measure_ne_zero nu lam (p 1) hr
  have he : m * phi (p 1) - Real.exp (-lam (p 1)) *
      (a + ((dn - dl) / 2 + 2 / (p 1)) * v) =
      -(pc2Measure nub lamb (p 1) * beta * psi (p 1)) / pc2Measure nu lam (p 1) := by
    apply (eq_div_iff hmu).mpr
    nlinarith only [hEL]
  rw [he]
  ring

/-- Structural decoupling beta=0 removes phi from the second Lagrangian.
The only dynamical premise is the explicitly defined full material equation. -/
theorem pc2_radial_conserved_of_decoupled (nu lam nub lamb phi psi : ℝ → ℝ)
    (m n dn dl v a : ℝ) (p : Fin 4 → ℝ)
    (hn : HasDerivAt nu dn (p 1)) (hl : HasDerivAt lam dl (p 1))
    (hp : HasDerivAt phi v (p 1)) (hv : HasDerivAt (deriv phi) a (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hEL : pc2OwnEuler nu lam phi m (p 1) +
      pc2RestForce nub lamb phi psi n 0 (p 1) = 0) :
    staticMixedDivergence nu lam (pc2Source lam phi m) p 1 = 0 := by
  simpa using pc2_radial_exchange nu lam nub lamb phi psi m n 0 dn dl v a
    p hn hl hp hv hr hs hEL

/-- At a regular point q is positive. Decoupling is sufficient, not necessary:
zeros of psi or phi' also kill this particular exchange. No division by a
field, field derivative or coupling is performed. -/
theorem pc2_radial_conserved_iff (nu lam nub lamb phi psi : ℝ → ℝ)
    (m n beta dn dl v a : ℝ) (p : Fin 4 → ℝ)
    (hn : HasDerivAt nu dn (p 1)) (hl : HasDerivAt lam dl (p 1))
    (hp : HasDerivAt phi v (p 1)) (hv : HasDerivAt (deriv phi) a (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hEL : pc2OwnEuler nu lam phi m (p 1) +
      pc2RestForce nub lamb phi psi n beta (p 1) = 0) :
    staticMixedDivergence nu lam (pc2Source lam phi m) p 1 = 0 ↔
      beta = 0 ∨ psi (p 1) = 0 ∨ v = 0 := by
  rw [pc2_radial_exchange nu lam nub lamb phi psi m n beta dn dl v a
    p hn hl hp hv hr hs hEL]
  simp [mul_eq_zero, ne_of_gt (radial_volume_factor_pos nub lamb nu lam (p 1)), or_assoc]

/-- Nonconstant material witness on the flat static background: phi=1/r,
psi=0, m=n=beta=0. The centre is excluded. This does not solve Einstein's
equations with this nonzero scalar stress. -/
theorem pc2_decoupled_inverse_witness (p : Fin 4 → ℝ)
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) :
    pc2OwnEuler (fun _ => 0) (fun _ => 0) (fun x => x⁻¹) 0 (p 1) +
      pc2RestForce (fun _ => 0) (fun _ => 0) (fun x => x⁻¹) (fun _ => 0) 0 0 (p 1) = 0 ∧
    staticMixedDivergence (fun _ => 0) (fun _ => 0)
      (pc2Source (fun _ => 0) (fun x => x⁻¹) 0) p 1 = 0 := by
  have hp := hasDerivAt_inv hr
  have hv : HasDerivAt (deriv (fun x : ℝ => x⁻¹)) (2 / (p 1) ^ 3) (p 1) := by
    rw [deriv_inv']
    convert (((hasDerivAt_id (p 1)).pow 2).inv (pow_ne_zero 2 hr)).neg using 1
    norm_num
    field_simp [hr]
    ring
  have hEL : pc2OwnEuler (fun _ => 0) (fun _ => 0) (fun x => x⁻¹) 0 (p 1) +
      pc2RestForce (fun _ => 0) (fun _ => 0) (fun x => x⁻¹) (fun _ => 0) 0 0 (p 1) = 0 := by
    rw [pc2_own_euler_eq _ _ _ 0 (p 1) 0 0 _ _
      (hasDerivAt_const _ 0) (hasDerivAt_const _ 0) hp hv hr, pc2_rest_force_eq]
    simp only [zero_mul, mul_zero, neg_zero, Real.exp_zero, sub_zero, zero_sub,
      add_zero, zero_div, zero_add, one_mul]
    field_simp [hr]
    ring
  exact ⟨hEL, pc2_radial_conserved_of_decoupled _ _ _ _ _ _ 0 0 0 0 _ _ p
    (hasDerivAt_const _ 0) (hasDerivAt_const _ 0) hp hv hr hs hEL⟩

end JanusAudit
````
