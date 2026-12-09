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
