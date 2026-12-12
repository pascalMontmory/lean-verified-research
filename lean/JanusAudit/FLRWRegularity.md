# JanusAudit/FLRWRegularity — source et preuves en Markdown

[Source Lean](FLRWRegularity.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `cd1e284df872bc08dbccef8c5a36d8194b9427b8e4713476fc48dd8b19a61ab1`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `JanusAudit.flrw_regular_nhds_of_differentiableOn_Ioo`
- `JanusAudit.flrw_metric_ricci00_of_contDiffOn_Ioo`
- `JanusAudit.flrw_metric_ricci11_of_contDiffOn_Ioo`

## Portée enregistrée

Derived audit obligation from Petit, Margnat, Zejli, EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w. DifferentiableOn a on open I, p0 in I and four pointwise nonvanishing assumptions imply neighbourhood differentiability and the four nonvanishing conditions. This auxiliary theorem needs only differentiability, not C2. No connection or curvature equality is assumed. Local coordinate result; C2 is an audit assumption, not printed on p.16. No assumption outside I=(l,r), no division by a\_prime. Pointwise a,u,sin(theta),D=1-k\*u^2 are nonzero. Lorentzian +--- interpretation requires D\>0 separately. No complete Ricci/Einstein, covariance, matter closure, E\_eff=E(94), physical clock/units identification or empirical validation.

Derived audit obligation from Petit, Margnat, Zejli, EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w. ContDiffOn real 2 a on open I and p0 in I construct hreg and both HasDerivAt premises, then apply flrw\_metric\_ricci00. R00=-3\*deriv(deriv a)(p0)/a(p0), for the metric-derived connection with the declared Ricci sign. No hreg, curvature identity, ODE or matter premise is assumed. Local coordinate result; C2 is an audit assumption, not printed on p.16. No assumption outside I=(l,r), no division by a\_prime. Pointwise a,u,sin(theta),D=1-k\*u^2 are nonzero. Lorentzian +--- interpretation requires D\>0 separately. No complete Ricci/Einstein, covariance, matter closure, E\_eff=E(94), physical clock/units identification or empirical validation.

Derived audit obligation from Petit, Margnat, Zejli, EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w. Same local C2 and nonvanishing assumptions construct hreg and both actual derivatives, then apply flrw\_metric\_ricci11. R11=(a(p0)\*deriv(deriv a)(p0)+2\*(deriv a(p0))^2+2\*k)/D with the declared Ricci sign. No hreg, curvature identity, ODE or matter premise is assumed. Local coordinate result; C2 is an audit assumption, not printed on p.16. No assumption outside I=(l,r), no division by a\_prime. Pointwise a,u,sin(theta),D=1-k\*u^2 are nonzero. Lorentzian +--- interpretation requires D\>0 separately. No complete Ricci/Einstein, covariance, matter closure, E\_eff=E(94), physical clock/units identification or empirical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.FLRWLocal
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
Source: Petit, Margnat, Zejli, EPJC 84:1226 (2024), p.16 (92a),
DOI 10.1140/epjc/s10052-024-13569-w, PDF SHA256
40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
The local regularity assumptions and Ricci identities below are audit results,
not claims printed on that page. Coordinates are (x^0,u,theta,phi).
We construct neighbourhood regularity from differentiability on an open interval,
then specialize the existing metric-derived Ricci results under C² on that interval.
No field equation, dust assumption, conservation law, or curvature identity is assumed.
The Ricci sign is the convention of flrwRicciFromMetric. Interpretation with
signature +--- additionally requires 1-k*u^2>0; mere nonzero permits ++--.
No global chart, covariance, matter closure, clock identification or empirical claim.
-/

namespace JanusAudit
open Filter Topology

/-- Differentiability on the time interval and pointwise nonvanishing suffice
for the regular neighbourhood required by the metric-to-Ricci transfer. -/
theorem flrw_regular_nhds_of_differentiableOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (hd : DifferentiableOn ℝ a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1 - k * (p 1)^2 ≠ 0) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ a (q 0) ∧ a (q 0) ≠ 0 ∧
      q 1 ≠ 0 ∧ Real.sin (q 2) ≠ 0 ∧ 1 - k * (q 1)^2 ≠ 0 := by
  have hI : Set.Ioo l r ∈ 𝓝 (p 0) := isOpen_Ioo.mem_nhds hp
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ a (q 0) :=
    (continuous_apply 0).continuousAt.tendsto.eventually (hd.eventually_differentiableAt hI)
  have hac : ContinuousAt (fun q : Fin 4 → ℝ => a (q 0)) p :=
    ContinuousAt.comp (f := fun q : Fin 4 → ℝ => q 0) (x := p)
      (hd.differentiableAt hI).continuousAt (continuous_apply 0).continuousAt
  have hsc : ContinuousAt (fun q : Fin 4 → ℝ => Real.sin (q 2)) p :=
    (Real.continuous_sin.comp (continuous_apply 2)).continuousAt
  have hDc : ContinuousAt (fun q : Fin 4 → ℝ => 1 - k * (q 1)^2) p :=
    (continuous_const.sub (continuous_const.mul ((continuous_apply 1).pow 2))).continuousAt
  filter_upwards [hdiff, hac.eventually_ne ha0,
    (continuous_apply 1).continuousAt.eventually_ne hu,
    hsc.eventually_ne hs, hDc.eventually_ne hD] with q hq haq huq hsq hDq
  exact ⟨hq, haq, huq, hsq, hDq⟩

/-- Temporal Ricci from the metric with C² only on an open time interval.
Stationary points are allowed; nonvanishing is required only at the point. -/
theorem flrw_metric_ricci00_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1 - k * (p 1)^2 ≠ 0) :
    flrwRicciFromMetric a k p 0 0 = -3 * deriv (deriv a) (p 0) / a (p 0) := by
  have hd : DifferentiableOn ℝ a (Set.Ioo l r) :=
    haC2.differentiableOn (by norm_num)
  have hderC1 : ContDiffOn ℝ 1 (deriv a) (Set.Ioo l r) :=
    haC2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hI : Set.Ioo l r ∈ 𝓝 (p 0) := isOpen_Ioo.mem_nhds hp
  exact flrw_metric_ricci00 a k p (deriv a (p 0)) (deriv (deriv a) (p 0))
    (flrw_regular_nhds_of_differentiableOn_Ioo a k l r p hd hp ha0 hu hs hD)
    (hd.differentiableAt hI).hasDerivAt
    ((hderC1.differentiableOn (by norm_num)).differentiableAt hI).hasDerivAt

/-- Radial Ricci from the same metric and local C² data, in the same Ricci convention. -/
theorem flrw_metric_ricci11_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1 - k * (p 1)^2 ≠ 0) :
    flrwRicciFromMetric a k p 1 1 =
      (a (p 0) * deriv (deriv a) (p 0) + 2 * (deriv a (p 0))^2 + 2*k) /
        (1 - k * (p 1)^2) := by
  have hd : DifferentiableOn ℝ a (Set.Ioo l r) :=
    haC2.differentiableOn (by norm_num)
  have hderC1 : ContDiffOn ℝ 1 (deriv a) (Set.Ioo l r) :=
    haC2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hI : Set.Ioo l r ∈ 𝓝 (p 0) := isOpen_Ioo.mem_nhds hp
  exact flrw_metric_ricci11 a k p (deriv a (p 0)) (deriv (deriv a) (p 0))
    (flrw_regular_nhds_of_differentiableOn_Ioo a k l r p hd hp ha0 hu hs hD)
    (hd.differentiableAt hI).hasDerivAt
    ((hderC1.differentiableOn (by norm_num)).differentiableAt hI).hasDerivAt

end JanusAudit
````
