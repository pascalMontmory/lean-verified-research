# JanusAudit/StaticDivergence — source et preuves en Markdown

[Source Lean](StaticDivergence.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `88206e28bb5ed8a7d139ed6953665d041eaf5cb0bdbc0520b1230a6067d9a3ae`.
- Déclarations de ce fichier dans le catalogue : **6**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `JanusAudit.static_weighted_radial_from_metric`
- `JanusAudit.static_weighted_radial_balance`
- `JanusAudit.static_weighted_radial_conservation_iff`
- `JanusAudit.static_positive_radial_divergence`
- `JanusAudit.static_positive_radial_conservation_iff`
- `JanusAudit.static_positive_zero_parameter_iff`

## Portée enregistrée

Full mixed covariant derivative contraction from staticConnection equals the integrated weightedRadialDivergence expression. Assumes nu,lambda differentiable at r, r!=0, sin(theta)!=0; no matter differentiability needed for this operator identity. Coordinates x0,r,theta,phi; signature +---. Physical interpretation r\>0, 0\<theta\<pi. Centre and axes excluded without physical singularity claim. No action-derived conservation, epsilon-mass normalization, full TOV or empirical validation. Candidate pending fresh common compilation and two independent reviews.

Under additional HasDerivAt Q dQ r and Pr dPr r, derives D\_r=-(Q\*dPr+Pr\*dQ+Q\*(nu\_prime\*(E+Pr)/2+2\*(Pr-Pt)/r)). Includes Q(r)=0; no division by weight. E and Pt arbitrary radial functions, no derivatives required. Coordinates x0,r,theta,phi; signature +---. Physical interpretation r\>0, 0\<theta\<pi. Centre and axes excluded without physical singularity claim. No action-derived conservation, epsilon-mass normalization, full TOV or empirical validation. Candidate pending fresh common compilation and two independent reviews.

Same derivatives and regular chart, additionally Q(r)!=0. Proves full radial divergence zero iff dPr+nu\_prime\*(E+Pr)/2+2\*(Pr-Pt)/r+Pr\*dQ/Q=0. Reuses the integrated reduced conservation criterion. Coordinates x0,r,theta,phi; signature +---. Physical interpretation r\>0, 0\<theta\<pi. Centre and axes excluded without physical singularity claim. No action-derived conservation, epsilon-mass normalization, full TOV or empirical validation. Candidate pending fresh common compilation and two independent reviews.

Published tensor (115), Q=1,E=rho\*c^2,Pr=Pt=epsilon\*pressure. With HasDerivAt pressure dp r and pointwise metric differentiability, derives D\_r=-(epsilon\*dp+nu\_prime\*(rho\*c^2+epsilon\*pressure)/2). c,epsilon real constants including zero. No density derivative. Coordinates x0,r,theta,phi; signature +---. Physical interpretation r\>0, 0\<theta\<pi. Centre and axes excluded without physical singularity claim. No action-derived conservation, epsilon-mass normalization, full TOV or empirical validation. Candidate pending fresh common compilation and two independent reviews.

Same assumptions as positive divergence. Proves D\_r=0 iff epsilon\*dp=-nu\_prime\*(rho\*c^2+epsilon\*pressure)/2. Does not assume or establish D\_r=0 independently. Coordinates x0,r,theta,phi; signature +---. Physical interpretation r\>0, 0\<theta\<pi. Centre and axes excluded without physical singularity claim. No action-derived conservation, epsilon-mass normalization, full TOV or empirical validation. Candidate pending fresh common compilation and two independent reviews.

At epsilon=0, only pointwise metric differentiability and regular chart needed: D\_r=0 iff nu\_prime=0 or rho=0 or c=0. Pressure arbitrary, no differentiability assumed. Fixed-metric specialization, not a Newtonian limit. Coordinates x0,r,theta,phi; signature +---. Physical interpretation r\>0, 0\<theta\<pi. Centre and axes excluded without physical singularity claim. No action-derived conservation, epsilon-mass normalization, full TOV or empirical validation. Candidate pending fresh common compilation and two independent reviews.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.StaticConnection
import JanusAudit.WeightedConservation

/-!
Radial conservation sub-obligation of eq-2024-tov-positive.
Source: src-2024-epjc, corpus doc-0771c7ed1ee7, EPJC 84:1226 (2024),
publisher PDF/printed p.19 (110a),(111),(115), p.20 (118).
SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
The divergence formulas below are derived coordinate calculations, not printed
identities. Coordinates (x0,r,theta,phi), signature +---. The mixed index order
is upper then lower. Only the radial component is claimed. No material
conservation, field equation, epsilon normalization, or TOV law is assumed.
-/
namespace JanusAudit

/-- Weighted radial diagonal (1,1) source. E and Pt need no derivative for
its radial divergence. For (115), Q=1, E=rho*c^2 and Pr=Pt=epsilon*p. -/
noncomputable def staticWeightedMixed (Q E Pr Pt : ℝ → ℝ)
    (p : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  if i = j then Q (p 1) * (![E (p 1), -Pr (p 1), -Pt (p 1), -Pt (p 1)] i) else 0

/-- Full coordinate contraction of the covariant derivative of a mixed source,
using the connection differentiated from the actual metric (110a). -/
noncomputable def staticMixedDivergence (nu lam : ℝ → ℝ)
    (S : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (p : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  (∑ i : Fin 4, flrwPartial (fun q => S q i j) p i) +
    ∑ i : Fin 4, ∑ k : Fin 4,
      (staticConnection nu lam p i i k * S p k j -
       staticConnection nu lam p k i j * S p i k)

/-- Bridge from the full contraction to the previously integrated reduced
expression. Pointwise metric differentiability suffices: no derivative of
connection is taken. Matter derivatives are not needed for this identity. -/
theorem static_weighted_radial_from_metric
    (nu lam Q E Pr Pt : ℝ → ℝ) (p : Fin 4 → ℝ)
    (hn : DifferentiableAt ℝ nu (p 1)) (hl : DifferentiableAt ℝ lam (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) :
    staticMixedDivergence nu lam (staticWeightedMixed Q E Pr Pt) p 1 =
      weightedRadialDivergence Q Pr (E (p 1)) (Pt (p 1))
        (deriv nu (p 1)) (deriv lam (p 1)) (p 1) := by
  unfold staticMixedDivergence
  rw [static_connection_from_metric nu lam p hn hl hr hs]
  simp [staticWeightedMixed, staticGammaField, staticGamma, flrwPartial,
    weightedRadialDivergence, radialConnection, Fin.sum_univ_succ, Fin.succ,
    Function.update, mul_neg]
  ring

/-- Unfactored balance, valid also when the weight vanishes at the point.
No division by Q or epsilon. The Q' Pr term is retained explicitly. -/
theorem static_weighted_radial_balance
    (nu lam Q E Pr Pt : ℝ → ℝ) (p : Fin 4 → ℝ) (dQ dPr : ℝ)
    (hn : DifferentiableAt ℝ nu (p 1)) (hl : DifferentiableAt ℝ lam (p 1))
    (hQ : HasDerivAt Q dQ (p 1)) (hPr : HasDerivAt Pr dPr (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) :
    staticMixedDivergence nu lam (staticWeightedMixed Q E Pr Pt) p 1 =
      -(Q (p 1) * dPr + Pr (p 1) * dQ + Q (p 1) *
        (deriv nu (p 1) * (E (p 1) + Pr (p 1)) / 2 +
         2 * (Pr (p 1) - Pt (p 1)) / (p 1))) := by
  rw [static_weighted_radial_from_metric nu lam Q E Pr Pt p hn hl hr hs]
  unfold weightedRadialDivergence
  rw [(hQ.mul hPr).neg.deriv]
  simp [radialConnection, Fin.sum_univ_succ]
  ring

/-- Applicability bridge to the existing factored weighted conservation law.
Only this factoring requires Q(r) != 0. -/
theorem static_weighted_radial_conservation_iff
    (nu lam Q E Pr Pt : ℝ → ℝ) (p : Fin 4 → ℝ) (dQ dPr : ℝ)
    (hn : DifferentiableAt ℝ nu (p 1)) (hl : DifferentiableAt ℝ lam (p 1))
    (hQ : HasDerivAt Q dQ (p 1)) (hPr : HasDerivAt Pr dPr (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) (hQ0 : Q (p 1) ≠ 0) :
    staticMixedDivergence nu lam (staticWeightedMixed Q E Pr Pt) p 1 = 0 ↔
      dPr + deriv nu (p 1) * (E (p 1) + Pr (p 1)) / 2 +
        2 * (Pr (p 1) - Pt (p 1)) / (p 1) + Pr (p 1) * dQ / Q (p 1) = 0 := by
  rw [static_weighted_radial_from_metric nu lam Q E Pr Pt p hn hl hr hs]
  exact weighted_radial_conservation_iff Q Pr (E (p 1)) (Pt (p 1))
    (deriv nu (p 1)) (deriv lam (p 1)) (p 1) dQ dPr hQ hPr hQ0

/-- Literal tensor (115), allowing an arbitrary radial density and constant c,
epsilon. The density need not be differentiable for this radial component. -/
noncomputable def staticPositiveSource (rho pressure : ℝ → ℝ) (c eps : ℝ) :=
  staticWeightedMixed (fun _ => 1) (fun r => rho r * c^2)
    (fun r => eps * pressure r) (fun r => eps * pressure r)

/-- Radial divergence of the published tensor, without assuming it vanishes.
Includes epsilon=0 and c=0 algebraically; physical c is positive. -/
theorem static_positive_radial_divergence
    (nu lam rho pressure : ℝ → ℝ) (c eps dp : ℝ) (p : Fin 4 → ℝ)
    (hn : DifferentiableAt ℝ nu (p 1)) (hl : DifferentiableAt ℝ lam (p 1))
    (hp : HasDerivAt pressure dp (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) :
    staticMixedDivergence nu lam (staticPositiveSource rho pressure c eps) p 1 =
      -(eps * dp + deriv nu (p 1) * (rho (p 1) * c^2 + eps * pressure (p 1)) / 2) := by
  unfold staticPositiveSource
  rw [static_weighted_radial_balance nu lam _ _ _ _ p 0 (eps * dp)
    hn hl (hasDerivAt_const _ 1) (hp.const_mul eps) hr hs]
  simp

/-- Conditional equilibrium criterion, not a proof of separate conservation
from the material action and not yet the rescaled equation (118). -/
theorem static_positive_radial_conservation_iff
    (nu lam rho pressure : ℝ → ℝ) (c eps dp : ℝ) (p : Fin 4 → ℝ)
    (hn : DifferentiableAt ℝ nu (p 1)) (hl : DifferentiableAt ℝ lam (p 1))
    (hp : HasDerivAt pressure dp (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) :
    staticMixedDivergence nu lam (staticPositiveSource rho pressure c eps) p 1 = 0 ↔
      eps * dp = -deriv nu (p 1) * (rho (p 1) * c^2 + eps * pressure (p 1)) / 2 := by
  rw [static_positive_radial_divergence nu lam rho pressure c eps dp p hn hl hp hr hs]
  constructor <;> intro h <;> linarith

/-- At epsilon=0 pressure disappears identically, even for a nondifferentiable
pressure function. This is a fixed-metric specialization, not a Newtonian limit. -/
theorem static_positive_zero_parameter_iff
    (nu lam rho pressure : ℝ → ℝ) (c : ℝ) (p : Fin 4 → ℝ)
    (hn : DifferentiableAt ℝ nu (p 1)) (hl : DifferentiableAt ℝ lam (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) :
    staticMixedDivergence nu lam (staticPositiveSource rho pressure c 0) p 1 = 0 ↔
      deriv nu (p 1) = 0 ∨ rho (p 1) = 0 ∨ c = 0 := by
  unfold staticPositiveSource
  simp only [zero_mul]
  rw [static_weighted_radial_balance nu lam _ _ _ _ p 0 0 hn hl
    (hasDerivAt_const _ 1) (hasDerivAt_const _ 0) hr hs]
  simp [mul_eq_zero, or_assoc]

end JanusAudit
````
