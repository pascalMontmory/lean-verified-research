# JanusAudit/FLRWIndexContraction — source et preuves en Markdown

[Source Lean](FLRWIndexContraction.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `923f205af9d89c64902edf2a77c6c53d8b96b448744f77e4d00996341e57d1a4`.
- Déclarations de ce fichier dans le catalogue : **10**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `JanusAudit.flrw_metric_coordinate_hasDerivAt`
- `JanusAudit.flrw_covariant_contraction_lower_eq_mixed`
- `JanusAudit.flrw_einstein_lower_eq_ricci`
- `JanusAudit.flrw_einstein_contracted_differentiable`
- `JanusAudit.flrw_einstein_covariant_contraction_eq_zero`
- `JanusAudit.flrw_covariant_contraction_eq_diagonal`
- `JanusAudit.flrw_einstein_covariant_eventuallyEq_lower`
- `JanusAudit.flrw_einstein_covariant_contracted_hasDerivAt`
- `JanusAudit.flrw_einstein_covariant_contraction_eq_mixed`
- `JanusAudit.flrw_einstein_from_ricci_contraction_eq_zero`

## Portée enregistrée

Actual metric coordinate HasDerivAt for every d,i,j; assumes DifferentiableAt a at p0 and D nonzero. Reuses existing time, radial and angular metric derivatives. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97). Explicit normalization of ambiguous printed all-lower indices. Unless weaker assumptions are stated, a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D nonzero. D\>0 additionally for +---; physical a\>0 separate. C2 ensures nonzero-weight derivatives only; full G C1 and tensor covariance are not asserted. No barred sector, separate matter conservation or empirical validation. Admission requires full fresh compilation and two independent reviews on identical sources and receipt.

For arbitrary mixed S, all sixteen own-row restrictions differentiable at the point, DifferentiableAt a at p0, and a(p0),u,sin(theta),D nonzero: contraction of the lowered field equals its mixed coordinate divergence. No C2 or interval hypothesis in this theorem. The product rule and the metric-derived connection prove the required contracted compatibility for arbitrary S; neither symmetry, conservation nor compatibility is assumed. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w. Audit normalization of the printed lower indices, not a literal transcription. Coordinate contraction only; no full C1 Einstein tensor, general covariance, barred sector, separate matter conservation or empirical validation. Candidate awaiting two final independent reviews on fresh full receipt and identical sources.

Lowering the mixed metric-derived Einstein field equals R\_mu\_nu - (1/2) R g\_mu\_nu, under the four chart exclusions. Algebraic index identification, not a curvature computation. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97). Explicit normalization of ambiguous printed all-lower indices. Unless weaker assumptions are stated, a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D nonzero. D\>0 additionally for +---; physical a\>0 separate. C2 ensures nonzero-weight derivatives only; full G C1 and tensor covariance are not asserted. No barred sector, separate matter conservation or empirical validation. Admission requires full fresh compilation and two independent reviews on identical sources and receipt.

C2 on Ioo(l,r) gives differentiability of all sixteen row-contracted Einstein restrictions, by neighbourhood identification; no temporal derivative of a spatial diagonal is required. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97). Explicit normalization of ambiguous printed all-lower indices. Unless weaker assumptions are stated, a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D nonzero. D\>0 additionally for +---; physical a\>0 separate. C2 ensures nonzero-weight derivatives only; full G C1 and tensor covariance are not asserted. No barred sector, separate matter conservation or empirical validation. Admission requires full fresh compilation and two independent reviews on identical sources and receipt.

For every nu, sum\_mu,alpha g^(mu alpha) \[partial\_alpha G\_mu\_nu - sum\_lam (Gamma^lam\_alpha\_mu G\_lam\_nu + Gamma^lam\_alpha\_nu G\_mu\_lam)\] = 0, with G defined by first-index lowering and identified with Ricci-minus-half-scalar-metric. Uses the established mixed divergence; neither conservation nor field equations are premises. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97). Explicit normalization of ambiguous printed all-lower indices. Unless weaker assumptions are stated, a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D nonzero. D\>0 additionally for +---; physical a\>0 separate. C2 ensures nonzero-weight derivatives only; full G C1 and tensor covariance are not asserted. No barred sector, separate matter conservation or empirical validation. Admission requires full fresh compilation and two independent reviews on identical sources and receipt.

Algebraic equality of the totalized double-sum operator and its diagonal-support reduction, for arbitrary a,k,T,p,nu with no differentiability or nonvanishing hypotheses. Establishes support only, not existence of any missing derivative. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w. Audit normalization of the printed lower indices, not a literal transcription. Coordinate contraction only; no full C1 Einstein tensor, general covariance, barred sector, separate matter conservation or empirical validation. Candidate awaiting two final independent reviews on fresh full receipt and identical sources.

Einstein independently defined from Ricci minus half scalar times metric equals the lowered mixed field on a neighbourhood. Requires DifferentiableOn a on Ioo(l,r), p0 inside, k constant and a(p0),u,sin(theta),D nonzero; C2 is not required. Supplies the neighbourhood premise before differentiating the identification. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w. Audit normalization of the printed lower indices, not a literal transcription. Coordinate contraction only; no full C1 Einstein tensor, general covariance, barred sector, separate matter conservation or empirical validation. Candidate awaiting two final independent reviews on fresh full receipt and identical sources.

HasDerivAt for every active coordinate restriction z -\> Gcov(update p mu z)\_mu\_nu of the independent Ricci definition; derivative value is its coordinate partial. Proven by the metric product rule and neighbourhood transfer, not by totalization. Requires a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D=1-k\*u^2 nonzero. D\>0 additionally for +---; a\>0 a separate physical convention. No nonzero a\_prime, field equation or conservation assumption. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w. Audit normalization of the printed lower indices, not a literal transcription. Coordinate contraction only; no full C1 Einstein tensor, general covariance, barred sector, separate matter conservation or empirical validation. Candidate awaiting two final independent reviews on fresh full receipt and identical sources.

The reduced covariant contraction of Einstein defined directly from Ricci equals the established full mixed coordinate divergence. Neighbourhood equality transfers only active partials. Compatibility is proved by the computed-connection bridge, not assumed. Requires a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D=1-k\*u^2 nonzero. D\>0 additionally for +---; a\>0 a separate physical convention. No nonzero a\_prime, field equation or conservation assumption. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w. Audit normalization of the printed lower indices, not a literal transcription. Coordinate contraction only; no full C1 Einstein tensor, general covariance, barred sector, separate matter conservation or empirical validation. Candidate awaiting two final independent reviews on fresh full receipt and identical sources.

Both the reduced covariant contraction and its totalized double-sum representation vanish for Einstein defined independently from Ricci. Reuses the existing mixed divergence; active derivatives exist by the separate HasDerivAt theorem. Requires a C2 on Ioo(l,r), p0 inside, k constant, a(p0),u,sin(theta),D=1-k\*u^2 nonzero. D\>0 additionally for +---; a\>0 a separate physical convention. No nonzero a\_prime, field equation or conservation assumption. Source: EPJC 84:1226 (2024), p.16 (92a), p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w. Audit normalization of the printed lower indices, not a literal transcription. Coordinate contraction only; no full C1 Einstein tensor, general covariance, barred sector, separate matter conservation or empirical validation. Candidate awaiting two final independent reviews on fresh full receipt and identical sources.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.FLRWEinsteinDivergence

/-!
Index normalization of (97), EPJC 84:1226 (2024), p.17, for (92a), p.16.
DOI 10.1140/epjc/s10052-024-13569-w; publisher PDF SHA256
40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
The printed repeated lower mu is replaced explicitly by sum g^{mu alpha}
nabla_alpha G_{mu nu}. This is an audit normalization, not a literal quote.
Only derivatives with alpha=mu survive for the diagonal inverse metric.
The bridge below states their differentiability explicitly; it does not assume
conservation or a field equation. No assertion that C2 implies the full G is C1.
-/

set_option maxHeartbeats 4000000
namespace JanusAudit
open Filter Topology

/-- First-index lowering in the diagonal chart of (92a). -/
noncomputable def flrwLowerFirst (a : ℝ → ℝ) (k : ℝ)
    (S : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (p : Fin 4 → ℝ)
    (mu nu : Fin 4) : ℝ := flrwMetricField a k p mu mu * S p mu nu

/-- Full coordinate formula, with both lower-index connection terms.
Off-diagonal derivative terms have zero weight. Under only contracted
regularity this is a contracted coordinate operator, not a full C1 tensor. -/
noncomputable def flrwCovariantContraction (a : ℝ → ℝ) (k : ℝ)
    (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (p : Fin 4 → ℝ)
    (nu : Fin 4) : ℝ :=
  ∑ mu : Fin 4, ∑ alpha : Fin 4,
    flrwInverse (a (p 0)) (p 1) k (Real.sin (p 2)) mu alpha *
      (flrwPartial (fun q => T q mu nu) p alpha -
       ∑ lam : Fin 4,
        (flrwConnectionFromMetric a k p lam alpha mu * T p lam nu +
         flrwConnectionFromMetric a k p lam alpha nu * T p mu lam))

/-- Actual metric derivatives along every coordinate, before any contraction. -/
theorem flrw_metric_coordinate_hasDerivAt (a : ℝ → ℝ) (k : ℝ)
    (p : Fin 4 → ℝ) (ha : DifferentiableAt ℝ a (p 0))
    (hD : 1-k*(p 1)^2 ≠ 0) (d i j : Fin 4) :
    HasDerivAt (fun z => flrwMetricField a k (Function.update p d z) i j)
      (flrwMetricJet (a (p 0)) (deriv a (p 0)) (p 1) k
        (Real.sin (p 2)) (Real.cos (p 2)) d i j) (p d) := by
  fin_cases d
  · simpa [flrwMetricField, flrwMetricJet] using
      flrw_metric_time_hasDerivAt a (p 0) (deriv a (p 0)) (p 1) k
        (Real.sin (p 2)) ha.hasDerivAt i j
  · simpa [flrwMetricField, flrwMetricJet] using
      flrw_metric_radial_hasDerivAt (a (p 0)) (p 1) k (Real.sin (p 2)) hD i j
  · simpa [flrwMetricField, flrwMetricJet] using
      flrw_metric_angular_hasDerivAt (a (p 0)) (p 1) k (p 2) i j
  · simpa [flrwMetricField, flrwMetricJet] using
      (hasDerivAt_const (p 3) (flrwMetricField a k p i j))

/-- The diagonal-chart product rule and computed metric connection give the
index bridge for any mixed field with the indicated contracted derivatives. -/
theorem flrw_covariant_contraction_lower_eq_mixed
    (a : ℝ → ℝ) (k : ℝ) (S : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (p : Fin 4 → ℝ) (ha : DifferentiableAt ℝ a (p 0))
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hD : 1-k*(p 1)^2 ≠ 0)
    (hS : ∀ mu nu : Fin 4, DifferentiableAt ℝ
      (fun z => S (Function.update p mu z) mu nu) (p mu)) (nu : Fin 4) :
    flrwCovariantContraction a k (flrwLowerFirst a k S) p nu =
      (∑ mu : Fin 4, flrwPartial (fun q => S q mu nu) p mu) +
       ∑ mu : Fin 4, ∑ lam : Fin 4,
        (flrwConnectionFromMetric a k p mu mu lam * S p lam nu -
         flrwConnectionFromMetric a k p lam mu nu * S p mu lam) := by
  have hd (mu : Fin 4) :
      flrwPartial (fun q => flrwLowerFirst a k S q mu nu) p mu =
        flrwMetricJet (a (p 0)) (deriv a (p 0)) (p 1) k
          (Real.sin (p 2)) (Real.cos (p 2)) mu mu mu * S p mu nu +
        flrwMetricField a k p mu mu * flrwPartial (fun q => S q mu nu) p mu := by
    simpa [flrwPartial, flrwLowerFirst] using
      ((flrw_metric_coordinate_hasDerivAt a k p ha hD mu mu mu).mul
        (hS mu nu).hasDerivAt).deriv
  unfold flrwCovariantContraction
  simp only [flrwInverse, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [hd]
  rw [flrw_connection_from_metric a k p ha ha0 hu hs hD]
  fin_cases nu <;>
    simp [flrwLowerFirst, flrwMetricField, flrwMetric, flrwMetricJet,
      flrwGamma, Fin.sum_univ_succ, Matrix.diagonal] <;>
    field_simp [ha0, hu, hs, hD] <;> ring

/-- Lowering the computed mixed Einstein tensor gives exactly R_mn-g_mn R/2.
This checks the tensor to which the normalized (97) is applied. -/
theorem flrw_einstein_lower_eq_ricci
    (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hD : 1-k*(p 1)^2 ≠ 0) (mu nu : Fin 4) :
    flrwLowerFirst a k (flrwEinsteinMixedFromMetric a k) p mu nu =
      flrwRicciFromMetric a k p mu nu -
        (1/2 : ℝ) * flrwScalarFromMetric a k p * flrwMetricField a k p mu nu := by
  fin_cases mu <;> fin_cases nu <;>
    simp [flrwLowerFirst, flrwEinsteinMixedFromMetric, flrwMetricField,
      flrwMetric, flrwInverse, Matrix.diagonal, Fin.sum_univ_succ] <;>
    field_simp [ha0, hu, hs, hD] <;> ring

/-- C2 supplies every contracted derivative of the mixed Einstein field.
The spatial diagonal is constant in its own spatial direction; its time
regularity is neither assumed nor needed here. -/
theorem flrw_einstein_contracted_differentiable
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hD : 1-k*(p 1)^2 ≠ 0) (mu nu : Fin 4) :
    DifferentiableAt ℝ
      (fun z => flrwEinsteinMixedFromMetric a k (Function.update p mu z) mu nu)
      (p mu) := by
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
  have ha : DifferentiableAt ℝ a (p 0) :=
    (haC2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hp)
  have hv : DifferentiableAt ℝ (deriv a) (p 0) :=
    ((haC2.deriv_of_isOpen isOpen_Ioo (by norm_num) :
      ContDiffOn ℝ 1 (deriv a) (Set.Ioo l r)).differentiableOn
        (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hp)
  have he : DifferentiableAt ℝ eps (p 0) :=
    (((hv.pow 2).add_const k).const_mul 3).div (ha.pow 2) (pow_ne_zero 2 ha0)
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
      (fun z => flrwEinsteinMixedFromMetric a k (Function.update p mu z) mu nu)
      =ᶠ[𝓝 (p mu)]
      (fun z => flrwIsotropicMixed eps P (Function.update p mu z) mu nu) := by
    filter_upwards [heq.comp_tendsto ht] with z hz
    exact congrArg (fun M => M mu nu) hz
  have hm : DifferentiableAt ℝ
      (fun z => flrwIsotropicMixed eps P (Function.update p mu z) mu nu) (p mu) := by
    fin_cases mu <;> fin_cases nu <;>
      simp [flrwIsotropicMixed, flrwIsotropicMixedValue]
    exact he
  exact hm.congr_of_eventuallyEq hentry

/-- Index-normalized (97) for (92a) as a contracted coordinate identity.
All nonzero-weight derivatives exist under C2, proved above. A full C1
covariant derivative tensor is not asserted under this minimal regularity. -/
theorem flrw_einstein_covariant_contraction_eq_zero
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hD : 1-k*(p 1)^2 ≠ 0)
    (nu : Fin 4) :
    flrwCovariantContraction a k
      (flrwLowerFirst a k (flrwEinsteinMixedFromMetric a k)) p nu = 0 := by
  rw [flrw_covariant_contraction_lower_eq_mixed a k _ p
    ((haC2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hp))
    ha0 hu hs hD
    (flrw_einstein_contracted_differentiable a k l r p haC2 hp ha0 hu hs hD)]
  exact flrw_einstein_divergence_from_metric_of_contDiffOn_Ioo
    a k l r p haC2 hp ha0 hu hs hD nu

/-- Independent covariant Einstein definition: no mixed diagonal or vanishing
divergence is part of this definition. -/
noncomputable def flrwEinsteinCovariantFromMetric (a : ℝ → ℝ) (k : ℝ)
    (p : Fin 4 → ℝ) (mu nu : Fin 4) : ℝ :=
  flrwRicciFromMetric a k p mu nu -
    (1/2 : ℝ) * flrwScalarFromMetric a k p * flrwMetricField a k p mu nu

/-- Reduced coordinate operator, using only the active derivatives alpha=mu.
This definition makes no reference to the other, possibly missing, derivatives. -/
noncomputable def flrwDiagonalCovariantContraction (a : ℝ → ℝ) (k : ℝ)
    (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (p : Fin 4 → ℝ)
    (nu : Fin 4) : ℝ :=
  ∑ mu : Fin 4,
    flrwInverse (a (p 0)) (p 1) k (Real.sin (p 2)) mu mu *
      (flrwPartial (fun q => T q mu nu) p mu -
       ∑ lam : Fin 4,
        (flrwConnectionFromMetric a k p lam mu mu * T p lam nu +
         flrwConnectionFromMetric a k p lam mu nu * T p mu lam))

/-- Algebraic support reduction, not a differentiability assertion. -/
theorem flrw_covariant_contraction_eq_diagonal
    (a : ℝ → ℝ) (k : ℝ) (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (p : Fin 4 → ℝ) (nu : Fin 4) :
    flrwCovariantContraction a k T p nu =
      flrwDiagonalCovariantContraction a k T p nu := by
  simp [flrwCovariantContraction, flrwDiagonalCovariantContraction,
    flrwInverse, Matrix.diagonal_apply]

/-- The Ricci definition and the lowered mixed field agree on a regular
neighbourhood, before any differentiation of their identification. -/
theorem flrw_einstein_covariant_eventuallyEq_lower
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (hd : DifferentiableOn ℝ a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hD : 1-k*(p 1)^2 ≠ 0) :
    flrwEinsteinCovariantFromMetric a k =ᶠ[𝓝 p]
      flrwLowerFirst a k (flrwEinsteinMixedFromMetric a k) := by
  filter_upwards [flrw_regular_nhds_of_differentiableOn_Ioo
    a k l r p hd hp ha0 hu hs hD] with q hq
  funext mu nu
  exact (flrw_einstein_lower_eq_ricci a k q
    hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2 mu nu).symm

/-- Every derivative used by the reduced operator exists for the independent
Ricci definition. No time derivative of a spatial diagonal is asserted. -/
theorem flrw_einstein_covariant_contracted_hasDerivAt
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hD : 1-k*(p 1)^2 ≠ 0) (mu nu : Fin 4) :
    HasDerivAt
      (fun z => flrwEinsteinCovariantFromMetric a k (Function.update p mu z) mu nu)
      (flrwPartial (fun q => flrwEinsteinCovariantFromMetric a k q mu nu) p mu)
      (p mu) := by
  have hd : DifferentiableOn ℝ a (Set.Ioo l r) := haC2.differentiableOn (by norm_num)
  have ha := hd.differentiableAt (isOpen_Ioo.mem_nhds hp)
  have heq := flrw_einstein_covariant_eventuallyEq_lower a k l r p hd hp ha0 hu hs hD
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
      (fun z => flrwEinsteinCovariantFromMetric a k (Function.update p mu z) mu nu)
      =ᶠ[𝓝 (p mu)]
      (fun z => flrwLowerFirst a k (flrwEinsteinMixedFromMetric a k)
        (Function.update p mu z) mu nu) := by
    filter_upwards [heq.comp_tendsto ht] with z hz
    exact congrArg (fun M => M mu nu) hz
  have hlow : DifferentiableAt ℝ
      (fun z => flrwLowerFirst a k (flrwEinsteinMixedFromMetric a k)
        (Function.update p mu z) mu nu) (p mu) :=
    (flrw_metric_coordinate_hasDerivAt a k p ha hD mu mu mu).differentiableAt.mul
      (flrw_einstein_contracted_differentiable a k l r p haC2 hp ha0 hu hs hD mu nu)
  exact (hlow.congr_of_eventuallyEq hentry).hasDerivAt

/-- Local derivative transfer connects the independent covariant Einstein
definition to the already computed mixed divergence, on the diagonal support. -/
theorem flrw_einstein_covariant_contraction_eq_mixed
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hD : 1-k*(p 1)^2 ≠ 0) (nu : Fin 4) :
    flrwDiagonalCovariantContraction a k (flrwEinsteinCovariantFromMetric a k) p nu =
      flrwEinsteinDivergenceFromMetric a k p nu := by
  have hd : DifferentiableOn ℝ a (Set.Ioo l r) := haC2.differentiableOn (by norm_num)
  have heq := flrw_einstein_covariant_eventuallyEq_lower a k l r p hd hp ha0 hu hs hD
  have hval := heq.eq_of_nhds
  have hpart (mu : Fin 4) :
      flrwPartial (fun q => flrwEinsteinCovariantFromMetric a k q mu nu) p mu =
      flrwPartial (fun q => flrwLowerFirst a k (flrwEinsteinMixedFromMetric a k)
        q mu nu) p mu := by
    apply flrw_partial_congr
    filter_upwards [heq] with q hq
    exact congrArg (fun M => M mu nu) hq
  calc
    _ = flrwDiagonalCovariantContraction a k
        (flrwLowerFirst a k (flrwEinsteinMixedFromMetric a k)) p nu := by
      simp only [flrwDiagonalCovariantContraction, hpart, hval]
    _ = flrwCovariantContraction a k
        (flrwLowerFirst a k (flrwEinsteinMixedFromMetric a k)) p nu :=
      (flrw_covariant_contraction_eq_diagonal a k _ p nu).symm
    _ = _ := flrw_covariant_contraction_lower_eq_mixed a k _ p
      (hd.differentiableAt (isOpen_Ioo.mem_nhds hp)) ha0 hu hs hD
      (flrw_einstein_contracted_differentiable a k l r p haC2 hp ha0 hu hs hD) nu

/-- Normalized (97) for Einstein defined directly from Ricci: the reduced
coordinate contraction vanishes, and equals the totalized double-sum formula.
The preceding HasDerivAt theorem supplies every active derivative under C2. -/
theorem flrw_einstein_from_ricci_contraction_eq_zero
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hD : 1-k*(p 1)^2 ≠ 0) (nu : Fin 4) :
    flrwDiagonalCovariantContraction a k (flrwEinsteinCovariantFromMetric a k) p nu = 0 ∧
    flrwCovariantContraction a k (flrwEinsteinCovariantFromMetric a k) p nu = 0 := by
  have hz : flrwDiagonalCovariantContraction a k
      (flrwEinsteinCovariantFromMetric a k) p nu = 0 := by
    rw [flrw_einstein_covariant_contraction_eq_mixed a k l r p haC2 hp ha0 hu hs hD]
    exact flrw_einstein_divergence_from_metric_of_contDiffOn_Ioo
      a k l r p haC2 hp ha0 hu hs hD nu
  exact ⟨hz, (flrw_covariant_contraction_eq_diagonal a k _ p nu).trans hz⟩

end JanusAudit
````
