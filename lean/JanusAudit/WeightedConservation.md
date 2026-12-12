# JanusAudit/WeightedConservation — source et preuves en Markdown

[Source Lean](WeightedConservation.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `c41b61b13412b3c0996c0d953c25ff94b54798dc56787220aeacae83d0d9623c`.
- Déclarations de ce fichier dans le catalogue : **11**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `JanusAudit.radial_volume_factor_eq`
- `JanusAudit.radial_volume_factor_pos`
- `JanusAudit.radial_volume_factor_hasDerivAt`
- `JanusAudit.radial_volume_logDeriv`
- `JanusAudit.radial_connection_from_metric_jet`
- `JanusAudit.weighted_radial_divergence_eq`
- `JanusAudit.weighted_radial_conservation_iff`
- `JanusAudit.weighted_isotropic_conservation_iff`
- `JanusAudit.static_volume_ratio_hasDerivAt`
- `JanusAudit.barred_interaction_conservation_iff`
- `JanusAudit.barred_pressure_scaled_of_conservation`

## Portée enregistrée

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Equality with the already computed determinant ratio on r≠0, s≠0; Q orientation (114)/(124).

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Exponential Q is strictly positive for all real inputs; extension at r=0 is not a determinant quotient there.

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Four HasDerivAt assumptions at r imply the derivative of exp(Delta/2); no conservation assumed.

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Four DifferentiableAt assumptions at r imply Q derivative divided by Q equals Delta derivative/2.

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Algebraic evaluation of diagonal metric first-jet quotients at r≠0,s≠0 gives Gamma vector (dn/2,dl/2,1/r,1/r). Geometric Levi-Civita interpretation and jet identification not formalized.

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). HasDerivAt Q and Pr, Q(r)≠0: reduced coordinate expression equals -Q times anisotropic residual. E,Pt,dn,dl are point values. Formal equality also at totalized r=0; geometric scope only r\>0 and sin(theta)≠0.

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Same hypotheses: vanishing reduced coordinate radial divergence iff anisotropic residual vanishes. No tensor bundle or field equation proof; geometry only on regular chart.

Derived obligation from EPJC 84:1226 (2024), p.17 (101)-(104), p.19 (110)-(114), p.20 (123)-(124). Same hypotheses and Pt=P(r): reduced radial divergence vanishes iff dP=-dn(E+P)/2-P\*dQ/Q. For (123), dn=barred nu derivative, P=-epsilon\*p; separate conservation is not deduced.

EPJC 84:1226 (2024), p.19 (110)-(111), p.20 (124). Four HasDerivAt assumptions, r≠0 and fixed s≠0. Derivative of determinant-defined Q obtained by equality to exp(Delta/2) on a neighbourhood avoiding zero. No claim at centre, no conservation or field equations.

Derived from EPJC 84:1226 (2024), p.19 (110),(114), p.20 (123)-(124). HasDerivAt Q,p and Q(r) nonzero. Substitute mixed P=-epsilon\*p, E=rho\*c^2 with barred metric derivative dnb. Reduced radial conservation iff epsilon\*dp=dnb\*(rho\*c^2-epsilon\*p)/2-epsilon\*p\*dQ/Q. No division by epsilon or c, including epsilon=0. Coordinate expression only; no field equation or matter derivation. Geometric interpretation only on regular spherical chart r\>0, sin(theta) nonzero.

Derived from EPJC 84:1226 (2024), p.19 (110),(114), p.20 (123)-(124). Same derivative hypotheses and reduced barred radial conservation, plus epsilon nonzero and c nonzero: dp/c^2=dnb/(2\*epsilon)\*(rho-epsilon\*p/c^2)-(p/c^2)\*dQ/Q. Conditional identity; no derivation of (125), no epsilon limit or field solution. Geometric interpretation only on regular spherical chart r\>0, sin(theta) nonzero.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.StaticMetrics
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
EPJC 84:1226 (2024), p.19 (110)-(114), p.20 (123)-(124), p.17 (101)-(104).
Derived obligations, not formulas claimed to be printed in the article.
Q has unbarred numerator and barred denominator. The connection in (114)
is BARRED. The generic coordinate calculation below accepts either metric:
use dnu = nuBar' for (114), and mixed pressures P = -epsilon*p for (123).
The geometric interpretation requires r>0 and sin(theta) != 0.
Only a reduced coordinate expression is formalized, not a tensor bundle,
Levi-Civita construction, field equations, or separate matter conservation.
-/
namespace JanusAudit

noncomputable def radialVolumeFactor (nu lam nub lamb : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (((nu r + lam r) - (nub r + lamb r)) / 2)

theorem radial_volume_factor_eq (nu lam nub lamb : ℝ → ℝ) (r s : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    staticVolumeRatio (nu r) (lam r) (nub r) (lamb r) r s =
      radialVolumeFactor nu lam nub lamb r :=
  static_volume_ratio _ _ _ _ _ _ hr hs

theorem radial_volume_factor_pos (nu lam nub lamb : ℝ → ℝ) (r : ℝ) :
    0 < radialVolumeFactor nu lam nub lamb r := Real.exp_pos _

theorem radial_volume_factor_hasDerivAt (nu lam nub lamb : ℝ → ℝ)
    (r dn dl dnb dlb : ℝ) (hn : HasDerivAt nu dn r) (hl : HasDerivAt lam dl r)
    (hnb : HasDerivAt nub dnb r) (hlb : HasDerivAt lamb dlb r) :
    HasDerivAt (radialVolumeFactor nu lam nub lamb)
      (radialVolumeFactor nu lam nub lamb r * ((dn + dl) - (dnb + dlb)) / 2) r := by
  convert (((hn.add hl).sub (hnb.add hlb)).div_const 2).exp using 1
  simp only [radialVolumeFactor]
  ring

theorem radial_volume_logDeriv (nu lam nub lamb : ℝ → ℝ) (r : ℝ)
    (hn : DifferentiableAt ℝ nu r) (hl : DifferentiableAt ℝ lam r)
    (hnb : DifferentiableAt ℝ nub r) (hlb : DifferentiableAt ℝ lamb r) :
    deriv (radialVolumeFactor nu lam nub lamb) r / radialVolumeFactor nu lam nub lamb r =
      ((deriv nu r + deriv lam r) - (deriv nub r + deriv lamb r)) / 2 := by
  rw [(radial_volume_factor_hasDerivAt nu lam nub lamb r _ _ _ _
    hn.hasDerivAt hl.hasDerivAt hnb.hasDerivAt hlb.hasDerivAt).deriv]
  field_simp [ne_of_gt (radial_volume_factor_pos nu lam nub lamb r)]
  ring

/-- The same derivative for the determinant-defined function, using equality
on a neighbourhood avoiding the coordinate centre. The angular value is fixed. -/
theorem static_volume_ratio_hasDerivAt (nu lam nub lamb : ℝ → ℝ)
    (r s dn dl dnb dlb : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (hn : HasDerivAt nu dn r) (hl : HasDerivAt lam dl r)
    (hnb : HasDerivAt nub dnb r) (hlb : HasDerivAt lamb dlb r) :
    HasDerivAt (fun x => staticVolumeRatio (nu x) (lam x) (nub x) (lamb x) x s)
      (radialVolumeFactor nu lam nub lamb r * ((dn + dl) - (dnb + dlb)) / 2) r := by
  apply (radial_volume_factor_hasDerivAt nu lam nub lamb r dn dl dnb dlb
    hn hl hnb hlb).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hr] with x hx
  exact radial_volume_factor_eq nu lam nub lamb x s hx hs

/-- The four Gamma^mu_(mu r) values used in the diagonal mixed contraction. -/
noncomputable def radialConnection (dn dl r : ℝ) : Fin 4 → ℝ :=
  ![dn / 2, dl / 2, 1 / r, 1 / r]

/-- Algebraic evaluation of (partial_r g_ii)/(2 g_ii), no sum on i.
The input vector is the radial first jet of the printed diagonal metric.
Its identification with a geometric connection is not a Lean theorem here. -/
theorem radial_connection_from_metric_jet (nu lam dn dl r s : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    (fun i : Fin 4 =>
      (![Real.exp nu * dn, -(Real.exp lam * dl), -2 * r, -2 * r * s ^ 2] i) /
      (2 * staticMetric nu lam r s i i)) = radialConnection dn dl r := by
  funext i
  fin_cases i <;> simp [staticMetric, radialConnection, Matrix.diagonal] <;>
    field_simp [hr, hs, Real.exp_ne_zero] <;> ring

/-- Expanded coordinate rule for the radial divergence of a diagonal (1,1)
tensor: partial_r(Q I^r_r) + sum Gamma^mu_(mu r) Q I^r_r
- sum Gamma^mu_(mu r) Q I^mu_mu. E and Pt are point values; no derivative of
them enters this component. This is a coordinate definition, not Div on a manifold. -/
noncomputable def weightedRadialDivergence
    (Q Pr : ℝ → ℝ) (E Pt dn dl r : ℝ) : ℝ :=
  deriv (fun x => -(Q x * Pr x)) r +
    (∑ i : Fin 4, radialConnection dn dl r i) * (-(Q r * Pr r)) -
    ∑ i : Fin 4, radialConnection dn dl r i * (Q r * (![E, -Pr r, -Pt, -Pt] i))

theorem weighted_radial_divergence_eq
    (Q Pr : ℝ → ℝ) (E Pt dn dl r dQ dPr : ℝ)
    (hQ : HasDerivAt Q dQ r) (hPr : HasDerivAt Pr dPr r) (hQ0 : Q r ≠ 0) :
    weightedRadialDivergence Q Pr E Pt dn dl r =
      -(Q r) * (dPr + dn * (E + Pr r) / 2 +
        2 * (Pr r - Pt) / r + Pr r * dQ / Q r) := by
  unfold weightedRadialDivergence
  rw [(hQ.mul hPr).neg.deriv]
  simp [radialConnection, Fin.sum_univ_succ]
  field_simp [hQ0]
  ring

theorem weighted_radial_conservation_iff
    (Q Pr : ℝ → ℝ) (E Pt dn dl r dQ dPr : ℝ)
    (hQ : HasDerivAt Q dQ r) (hPr : HasDerivAt Pr dPr r) (hQ0 : Q r ≠ 0) :
    weightedRadialDivergence Q Pr E Pt dn dl r = 0 ↔
      dPr + dn * (E + Pr r) / 2 + 2 * (Pr r - Pt) / r + Pr r * dQ / Q r = 0 := by
  rw [weighted_radial_divergence_eq Q Pr E Pt dn dl r dQ dPr hQ hPr hQ0]
  exact mul_eq_zero.trans (or_iff_right (neg_ne_zero.mpr hQ0))

theorem weighted_isotropic_conservation_iff
    (Q P : ℝ → ℝ) (E dn dl r dQ dP : ℝ)
    (hQ : HasDerivAt Q dQ r) (hP : HasDerivAt P dP r) (hQ0 : Q r ≠ 0) :
    weightedRadialDivergence Q P E (P r) dn dl r = 0 ↔
      dP = -dn * (E + P r) / 2 - P r * dQ / Q r := by
  rw [weighted_radial_conservation_iff Q P E (P r) dn dl r dQ dP hQ hP hQ0]
  simp only [sub_self, mul_zero, zero_div, add_zero]
  constructor <;> intro h <;> linarith

/-- EPJC p.20 (123), with the barred connection: spatial mixed entries
are +epsilon*p, hence P=-epsilon*p. This equivalence does not assume a
field equation. No division by epsilon or c; epsilon=0 is included. -/
theorem barred_interaction_conservation_iff
    (Q p : ℝ → ℝ) (rho c eps dnb dlb r dQ dp : ℝ)
    (hQ : HasDerivAt Q dQ r) (hp : HasDerivAt p dp r) (hQ0 : Q r ≠ 0) :
    weightedRadialDivergence Q (fun x => -(eps * p x))
      (rho * c ^ 2) (-(eps * p r)) dnb dlb r = 0 ↔
      eps * dp = dnb * (rho * c ^ 2 - eps * p r) / 2 - eps * p r * dQ / Q r := by
  rw [weighted_isotropic_conservation_iff Q (fun x => -(eps * p x))
    (rho * c ^ 2) dnb dlb r dQ (-(eps * dp)) hQ (hp.const_mul eps).neg hQ0]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> linarith

/-- Dividing the preceding conditional conservation by epsilon*c^2.
This is a derived coordinate identity, NOT a derivation of (125). -/
theorem barred_pressure_scaled_of_conservation
    (Q p : ℝ → ℝ) (rho c eps dnb dlb r dQ dp : ℝ)
    (hQ : HasDerivAt Q dQ r) (hp : HasDerivAt p dp r) (hQ0 : Q r ≠ 0)
    (he : eps ≠ 0) (hc : c ≠ 0)
    (hdiv : weightedRadialDivergence Q (fun x => -(eps * p x))
      (rho * c ^ 2) (-(eps * p r)) dnb dlb r = 0) :
    dp / c ^ 2 = dnb / (2 * eps) * (rho - eps * p r / c ^ 2) -
      (p r / c ^ 2) * dQ / Q r := by
  have h := (barred_interaction_conservation_iff Q p rho c eps dnb dlb r dQ dp
    hQ hp hQ0).mp hdiv
  calc
    dp / c ^ 2 = (eps * dp) / (eps * c ^ 2) := by
      field_simp [he, hc]
      ring
    _ = dnb / (2 * eps) * (rho - eps * p r / c ^ 2) -
        (p r / c ^ 2) * dQ / Q r := by
      rw [h]
      field_simp [he, hc, hQ0]
      ring

end JanusAudit
````
