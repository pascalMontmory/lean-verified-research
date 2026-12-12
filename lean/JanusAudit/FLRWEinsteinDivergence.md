# JanusAudit/FLRWEinsteinDivergence — source et preuves en Markdown

[Source Lean](FLRWEinsteinDivergence.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `004cc6c6a57c31fe34395a5b6b2d4236e895737f234a300c8c26e87ceaa14b7b`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `JanusAudit.flrw_einstein_divergence_time_from_metric_of_contDiffOn_Ioo`
- `JanusAudit.flrw_einstein_divergence_space_from_metric_of_contDiffOn_Ioo`
- `JanusAudit.flrw_einstein_divergence_from_metric_of_contDiffOn_Ioo`

## Portée enregistrée

Only D0\[G\](p)=0 for G=flrwEinsteinMixedFromMetric, with the full coordinate (1,1) divergence using flrwConnectionFromMetric from (92a), EPJC 84:1226 (2024) p.16, a local prerequisite for (97) p.17. Requires a C2 on Ioo(l,r), p0 inside, k constant real, a(p0),p1,sin(p2),1-k\*(p1)^2 nonzero. Derives neighbourhood diagonal identification and transfers actual temporal-column partials; uses P=-s and derives the energy-entry derivative, without assuming isotropy, conservation or field equations. No a\_prime nonvanishing or third derivative needed. D\>0 additionally required for +---, a\>0 for physical scale. Spatial components, general covariance and index reconciliation with printed (97), barred sector and separate matter conservation remain open. No empirical validation. Candidate awaiting two fresh independent reviews and coordinator admission.

All three spatial components D\_i\[G\]=0 for i!=0: prove HasDerivAt with derivative zero for every contracted spatial-column restriction by neighbourhood equality and local constancy, then cancel the difference of both complete connection sums (neither sum is generally zero). Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97); metric-derived coordinate calculation. Requires a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D=1-k\*u^2 nonzero. No a\_prime nonvanishing, C3, matter or field equation. D\>0 additionally for +---; a\>0 is a separate physical convention. No reconciliation with the printed all-lower indices, general covariance, barred sector, separate conservation or empirical validation. Candidate admission requires fresh full compilation and two independent reviews on identical sources and receipt. C2 supplies the contracted derivatives but does not assert that the full Einstein field is C1.

All four mixed coordinate divergence components vanish, combining the new spatial result with the unchanged integrated temporal theorem. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97); metric-derived coordinate calculation. Requires a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D=1-k\*u^2 nonzero. No a\_prime nonvanishing, C3, matter or field equation. D\>0 additionally for +---; a\>0 is a separate physical convention. No reconciliation with the printed all-lower indices, general covariance, barred sector, separate conservation or empirical validation. Candidate admission requires fresh full compilation and two independent reviews on identical sources and receipt. C2 supplies the contracted derivatives but does not assert that the full Einstein field is C1.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.FLRWEinstein
import JanusAudit.FLRWDivergence

/-!
Local coordinate obligations towards (97), EPJC 84:1226 (2024), p.17,
from the metric (92a), p.16. DOI 10.1140/epjc/s10052-024-13569-w.
Publisher PDF SHA256: 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
This is an audit derivation, not the full printed covariant identity.
G is constructed from metric derivatives, Ricci and its contractions.
Its diagonal form is proved on a neighbourhood, never a premise.
C2 suffices for the contracted derivatives: no temporal derivative of the
spatial diagonal value is needed. k is constant and a'=0 is allowed.
The four nonvanishing conditions describe a regular coordinate chart.
Signature +--- additionally needs D>0; a>0 is a separate physical convention.
No field equation, matter conservation, barred sector or empirical claim.
-/

namespace JanusAudit
open Filter Topology

/-- Full coordinate divergence of the metric-derived mixed Einstein field.
Temporal and spatial components are proved below on the regular chart. -/
noncomputable def flrwEinsteinDivergenceFromMetric
    (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) (nu : Fin 4) : ℝ :=
  (∑ mu : Fin 4,
    flrwPartial (fun q => flrwEinsteinMixedFromMetric a k q mu nu) p mu) +
    ∑ mu : Fin 4, ∑ lam : Fin 4,
      (flrwConnectionFromMetric a k p mu mu lam *
        flrwEinsteinMixedFromMetric a k p lam nu -
       flrwConnectionFromMetric a k p lam mu nu *
        flrwEinsteinMixedFromMetric a k p mu lam)

/-- D0[G](p)=0 under local C2 regularity. The connection, Einstein entries,
and differentiated entries all come from the metric (92a). -/
theorem flrw_einstein_divergence_time_from_metric_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    flrwEinsteinDivergenceFromMetric a k p 0 = 0 := by
  let eps : ℝ → ℝ := fun t => 3*((deriv a t)^2+k)/(a t)^2
  let P : ℝ → ℝ := fun t =>
    -( (2*a t*deriv (deriv a) t+(deriv a t)^2+k)/(a t)^2 )
  have heq : (fun q => flrwEinsteinMixedFromMetric a k q) =ᶠ[𝓝 p]
      (fun q => flrwIsotropicMixed eps P q) := by
    filter_upwards [flrw_einstein_mixed_eventuallyEq_of_contDiffOn_Ioo
      a k l r p haC2 hp ha0 hu hs hD] with q hq
    rw [hq]
    funext m n
    simp [flrwIsotropicMixed, flrwIsotropicMixedValue, Matrix.diagonal, eps, P]
  have hvalue : flrwEinsteinMixedFromMetric a k p = flrwIsotropicMixed eps P p :=
    heq.self_of_nhds
  have htransfer : flrwEinsteinDivergenceFromMetric a k p 0 =
      flrwIsotropicDivergence a eps P k p 0 := by
    unfold flrwEinsteinDivergenceFromMetric flrwIsotropicDivergence
    rw [hvalue]
    congr 1
    apply Finset.sum_congr rfl
    intro mu _
    apply flrw_partial_congr
    filter_upwards [heq] with q hq
    exact congrArg (fun M => M mu 0) hq
  have hI : Set.Ioo l r ∈ 𝓝 (p 0) := isOpen_Ioo.mem_nhds hp
  have ha : HasDerivAt a (deriv a (p 0)) (p 0) :=
    ((haC2.differentiableOn (by norm_num)).differentiableAt hI).hasDerivAt
  have hC1 : ContDiffOn ℝ 1 (deriv a) (Set.Ioo l r) :=
    haC2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hva : HasDerivAt (deriv a) (deriv (deriv a) (p 0)) (p 0) :=
    ((hC1.differentiableOn (by norm_num)).differentiableAt hI).hasDerivAt
  have he : HasDerivAt eps
      (6*deriv a (p 0)*(a (p 0)*deriv (deriv a) (p 0)-(deriv a (p 0))^2-k)/
        (a (p 0))^3) (p 0) := by
    convert (((hva.pow 2).add_const k).const_mul 3).div (ha.pow 2)
      (pow_ne_zero 2 ha0) using 1
    field_simp [ha0]
    ring
  rw [htransfer, flrw_isotropic_divergence_time_from_metric
    a eps P k p _ _ ha he ha0 hu hs hD]
  dsimp [eps, P]
  field_simp [ha0]
  ring

/-- Spatial coordinate divergence from (92a), p.16, toward (97), p.17.
C2 is sufficient: the differentiated spatial diagonal entry is constant along
its own spatial coordinate. No third derivative or matter equation is used. -/
theorem flrw_einstein_divergence_space_from_metric_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    ∀ i : Fin 4, i ≠ 0 → flrwEinsteinDivergenceFromMetric a k p i = 0 := by
  let eps : ℝ → ℝ := fun t => 3*((deriv a t)^2+k)/(a t)^2
  let P : ℝ → ℝ := fun t =>
    -((2*a t*deriv (deriv a) t+(deriv a t)^2+k)/(a t)^2)
  have heq : (fun q => flrwEinsteinMixedFromMetric a k q) =ᶠ[𝓝 p]
      (fun q => flrwIsotropicMixed eps P q) := by
    filter_upwards [flrw_einstein_mixed_eventuallyEq_of_contDiffOn_Ioo
      a k l r p haC2 hp ha0 hu hs hD] with q hq
    rw [hq]
    funext m n
    simp [flrwIsotropicMixed, flrwIsotropicMixedValue, Matrix.diagonal, eps, P]
  intro i hi
  -- These are genuine derivatives, not merely values of totalized `deriv`.
  have hderiv (mu : Fin 4) : HasDerivAt
      (fun z => flrwEinsteinMixedFromMetric a k (Function.update p mu z) mu i)
      0 (p mu) := by
    have hc : Continuous (fun z : ℝ => Function.update p mu z) := by
      apply continuous_pi
      intro j
      by_cases hj : j = mu
      · subst j
        simpa using (continuous_id : Continuous (fun z : ℝ => z))
      · simpa [Function.update_noteq hj] using
          (continuous_const : Continuous (fun _ : ℝ => p j))
    have ht : Tendsto (fun z : ℝ => Function.update p mu z) (𝓝 (p mu)) (𝓝 p) := by
      simpa [ContinuousAt] using (hc.continuousAt :
        ContinuousAt (fun z : ℝ => Function.update p mu z) (p mu))
    have hentry :
        (fun z => flrwEinsteinMixedFromMetric a k (Function.update p mu z) mu i)
        =ᶠ[𝓝 (p mu)]
        (fun z => flrwIsotropicMixed eps P (Function.update p mu z) mu i) := by
      filter_upwards [heq.comp_tendsto ht] with z hz
      exact congrArg (fun M => M mu i) hz
    have hconst :
        (fun z : ℝ => flrwIsotropicMixed eps P (Function.update p mu z) mu i) =
        (fun _ : ℝ => flrwIsotropicMixed eps P p mu i) := by
      fin_cases i
      · exact (hi rfl).elim
      all_goals fin_cases mu <;> simp [flrwIsotropicMixed, flrwIsotropicMixedValue]
    have hmodel : HasDerivAt
        (fun z => flrwIsotropicMixed eps P (Function.update p mu z) mu i)
        0 (p mu) := by
      rw [hconst]
      exact hasDerivAt_const _ _
    exact hmodel.congr_of_eventuallyEq hentry
  have hpartials : (∑ mu : Fin 4,
      flrwPartial (fun q => flrwEinsteinMixedFromMetric a k q mu i) p mu) = 0 := by
    apply Finset.sum_eq_zero
    intro mu _
    exact (hderiv mu).deriv
  have hvalue : flrwEinsteinMixedFromMetric a k p = flrwIsotropicMixed eps P p :=
    heq.self_of_nhds
  have ha : DifferentiableAt ℝ a (p 0) :=
    (haC2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hp)
  unfold flrwEinsteinDivergenceFromMetric
  rw [hpartials, hvalue, flrw_connection_from_metric a k p ha ha0 hu hs hD]
  fin_cases i
  · exact (hi rfl).elim
  all_goals simp [flrwPartial, flrwIsotropicMixed, flrwIsotropicMixedValue,
    flrwGamma, Fin.sum_univ_succ, Fin.succ] <;> ring

/-- All four components of the local mixed coordinate divergence vanish.
The temporal component is reused verbatim, not reproved. The printed all-lower
index convention of (97) still requires a separate metric-compatibility bridge. -/
theorem flrw_einstein_divergence_from_metric_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    ∀ i : Fin 4, flrwEinsteinDivergenceFromMetric a k p i = 0 := by
  intro i
  by_cases hi : i = 0
  · subst i
    exact flrw_einstein_divergence_time_from_metric_of_contDiffOn_Ioo
      a k l r p haC2 hp ha0 hu hs hD
  · exact flrw_einstein_divergence_space_from_metric_of_contDiffOn_Ioo
      a k l r p haC2 hp ha0 hu hs hD i hi

end JanusAudit
````
