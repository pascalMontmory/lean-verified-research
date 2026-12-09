# JanusAudit/FLRWLocal — source et preuves en Markdown

[Source Lean](FLRWLocal.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `0b998d8c9c4a3deb78e0edb239031fec1ed8c2b0e557d1e7ce14d8f4f91b06f4`.
- Déclarations de ce fichier dans le catalogue : **4**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.flrw_partial_congr`
- `JanusAudit.flrw_ricci_from_metric_eq`
- `JanusAudit.flrw_metric_ricci00`
- `JanusAudit.flrw_metric_ricci11`

## Portée enregistrée

Derived from EPJC 84:1226 (2024), p.16 (92a). Coordinate partial derivatives preserve neighbourhood equality; proved using continuity of coordinate updates and EventuallyEq.deriv\_eq. No geometric regularity required for this congruence lemma. Explicit C3 Ricci convention; +--- interpretation requires 1-k\*u^2\>0. No complete Ricci computation, Einstein, dust constraints derivation, matter closure, empirical validation or manifold/covariance proof.

Derived from EPJC 84:1226 (2024), p.16 (92a). Ricci of the metric-derived connection equals Ricci of the explicit connection for every pair of indices. hreg assumes differentiability of a and nonzero a,u,sin(theta),1-k\*u^2 on a neighbourhood. No connection or curvature identity is assumed. Explicit C3 Ricci convention; +--- interpretation requires 1-k\*u^2\>0. No complete Ricci computation, Einstein, dust constraints derivation, matter closure, empirical validation or manifold/covariance proof.

Derived from EPJC 84:1226 (2024), p.16 (92a). R00=-3\*w/a for the metric-derived connection. hreg assumes neighbourhood differentiability and regularity; HasDerivAt a v and HasDerivAt (deriv a) w at the point. No ODE or matter premise. Explicit C3 Ricci convention; +--- interpretation requires 1-k\*u^2\>0. No complete Ricci computation, Einstein, dust constraints derivation, matter closure, empirical validation or manifold/covariance proof.

Derived from EPJC 84:1226 (2024), p.16 (92a). R11=(a\*w+2\*v^2+2\*k)/(1-k\*u^2) for the metric-derived connection under the same neighbourhood regularity and two actual derivative hypotheses. No ODE or matter premise. Explicit C3 Ricci convention; +--- interpretation requires 1-k\*u^2\>0. No complete Ricci computation, Einstein, dust constraints derivation, matter closure, empirical validation or manifold/covariance proof.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.FLRWCurvature

/-! Local transfer for EPJC 84:1226 (2024), p.16 (92a).
The hypotheses assert differentiability and regularity on a neighbourhood,
not any curvature identity, field equation, or matter conservation.
Coordinate Ricci only; no manifold or covariance construction. -/
namespace JanusAudit
open Filter Topology

/-- Actual coordinate partials respect equality on a neighbourhood. -/
theorem flrw_partial_congr (f g : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ)
    (h : f =ᶠ[𝓝 p] g) (d : Fin 4) :
    flrwPartial f p d = flrwPartial g p d := by
  have hc : Continuous (fun z : ℝ => Function.update p d z) := by
    apply continuous_pi
    intro i
    by_cases hi : i = d
    · subst i
      simpa using (continuous_id : Continuous (fun z : ℝ => z))
    · simpa [Function.update_noteq hi] using (continuous_const : Continuous (fun _ : ℝ => p i))
  have ht : Tendsto (fun z : ℝ => Function.update p d z) (𝓝 (p d)) (𝓝 p) := by
    simpa [ContinuousAt] using (hc.continuousAt : ContinuousAt (fun z : ℝ => Function.update p d z) (p d))
  exact (h.comp_tendsto ht).deriv_eq

/-- Ricci defined by differentiating the connection built from the metric itself. -/
noncomputable def flrwRicciFromMetric (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ)
    (m n : Fin 4) : ℝ :=
  ∑ i : Fin 4,
    (flrwPartial (fun q => flrwConnectionFromMetric a k q i m n) p i -
     flrwPartial (fun q => flrwConnectionFromMetric a k q i m i) p n +
     ∑ j : Fin 4, (flrwConnectionFromMetric a k p i i j * flrwConnectionFromMetric a k p j m n -
       flrwConnectionFromMetric a k p i n j * flrwConnectionFromMetric a k p j m i))

/-- The differential transfer is proved, with explicit neighbourhood regularity.
This condition is weaker than demanding a globally smooth scale factor. -/
theorem flrw_ricci_from_metric_eq (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ)
    (hreg : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ a (q 0) ∧ a (q 0) ≠ 0 ∧
      q 1 ≠ 0 ∧ Real.sin (q 2) ≠ 0 ∧ 1-k*(q 1)^2 ≠ 0) (m n : Fin 4) :
    flrwRicciFromMetric a k p m n = flrwCoordinateRicci a k p m n := by
  have he : (fun q => flrwConnectionFromMetric a k q) =ᶠ[𝓝 p] flrwGammaField a k := by
    filter_upwards [hreg] with q hq
    exact flrw_connection_from_metric a k q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2
  have hp := he.eq_of_nhds
  have hd (i j l d : Fin 4) :
      flrwPartial (fun q => flrwConnectionFromMetric a k q i j l) p d =
      flrwPartial (fun q => flrwGammaField a k q i j l) p d := by
    apply flrw_partial_congr
    filter_upwards [he] with q hq
    exact congrFun (congrFun (congrFun hq i) j) l
  simp only [flrwRicciFromMetric, flrwCoordinateRicci, hd, hp]

/-- Temporal Ricci directly from the metric on a regular neighbourhood. -/
theorem flrw_metric_ricci00 (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) (v w : ℝ)
    (hreg : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ a (q 0) ∧ a (q 0) ≠ 0 ∧
      q 1 ≠ 0 ∧ Real.sin (q 2) ≠ 0 ∧ 1-k*(q 1)^2 ≠ 0)
    (ha : HasDerivAt a v (p 0)) (hv : HasDerivAt (deriv a) w (p 0)) :
    flrwRicciFromMetric a k p 0 0 = -3*w/a (p 0) := by
  rw [flrw_ricci_from_metric_eq a k p hreg]
  exact flrw_ricci00 a k p v w ha hv (hreg.self_of_nhds.2.1)

/-- Radial Ricci directly from the metric on a regular neighbourhood. -/
theorem flrw_metric_ricci11 (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) (v w : ℝ)
    (hreg : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ a (q 0) ∧ a (q 0) ≠ 0 ∧
      q 1 ≠ 0 ∧ Real.sin (q 2) ≠ 0 ∧ 1-k*(q 1)^2 ≠ 0)
    (ha : HasDerivAt a v (p 0)) (hv : HasDerivAt (deriv a) w (p 0)) :
    flrwRicciFromMetric a k p 1 1 =
      (a (p 0)*w+2*v^2+2*k)/(1-k*(p 1)^2) := by
  rw [flrw_ricci_from_metric_eq a k p hreg]
  have h := hreg.self_of_nhds
  exact flrw_ricci11 a k p v w ha hv h.2.1 h.2.2.1 h.2.2.2.2

end JanusAudit
````
