# JanusAudit/FLRWRicci22 — source et preuves en Markdown

[Source Lean](FLRWRicci22.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `5fe253c7ef6adbcbbf1693d22633c6cd12a895bf5a67bd56ef9303e5021d1441`.
- Déclarations de ce fichier dans le catalogue : **13**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.flrw_ricci22_expansion_eq`
- `JanusAudit.flrw_ricci22_expansion_degenerate`
- `JanusAudit.flrw_gamma022_hasDerivAt`
- `JanusAudit.flrw_gamma122_hasDerivAt`
- `JanusAudit.flrw_gamma323_hasDerivAt`
- `JanusAudit.flrw_ricci22_derivative_sum`
- `JanusAudit.flrw_ricci22_trace_derivative`
- `JanusAudit.flrw_ricci22_product_sum`
- `JanusAudit.flrw_ricci22_cross_sum`
- `JanusAudit.flrw_ricci22_eq_expansion`
- `JanusAudit.flrw_ricci22`
- `JanusAudit.flrw_metric_ricci22`
- `JanusAudit.flrw_metric_ricci22_of_contDiffOn_Ioo`

## Portée enregistrée

Scalar rational identity for flrwRicci22Expansion, with independent real a,v,w,u,k,s,c and a,u,s,D=1-k\*u^2 nonzero. No differentiation or curvature assertion in this lemma. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

Exact evaluation of the totalized scalar expression at a=u=k=s=1 and v=w=c=0: D=0 and value 3 instead of 2. Excludes dropping D!=0 in this scalar identity only; outside the metric chart, no physical counterexample. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

Actual derivative of a(t)\*deriv a(t)\*u^2 at x under HasDerivAt a v x and HasDerivAt (deriv a) w x; no nonvanishing assumption. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

Actual derivative of -u\*(1-k\*u^2) for any real k,u, including D=0 as polynomial algebra. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

Actual derivative of cos(theta)/sin(theta) under sin(theta)!=0; sine and cosine are both differentiated. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

First derivative sum in coordinate R22, computed using the time and radial derivative lemmas under the two HasDerivAt assumptions. No nonvanishing premise needed for this sum. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

Second unsigned derivative sum in coordinate R22 equals the quotient derivative of cos/sin, requiring sin(theta)!=0; subtracted by the Ricci convention. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

First quadratic contraction equals its uncancelled rational expression for arbitrary a,k,p. Denominators are not cancelled here; cancellation using D!=0 occurs in flrw\_ricci22\_expansion\_eq. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

Second unsigned quadratic contraction equals its uncancelled rational expression for arbitrary a,k,p; subtracted by the Ricci convention. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

Actual coordinate Ricci22 equals flrwRicci22Expansion under two HasDerivAt assumptions and sin(theta)!=0, by the four sums. This bridge does not yet cancel a,u,D. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

Coordinate R22=(a\*w+2\*v^2+2\*k)\*u^2 under HasDerivAt a v, HasDerivAt (deriv a) w and nonzero a,u,sin(theta),D. Computed contraction; no isotropy premise. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

Metric-derived R22=(a\*w+2\*v^2+2\*k)\*u^2 under neighbourhood differentiability and nonvanishing a,u,sin(theta),D, plus the two pointwise HasDerivAt premises. Reuses the proved neighbourhood transfer. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

Metric-derived R22=(a\*a\_second+2\*a\_prime^2+2\*k)\*u^2 under ContDiffOn real 2 a on Ioo l r, p0 in Ioo l r, and pointwise nonzero a,u,sin(theta),D. Constructs neighbourhood data and both actual derivatives; no regularity assumed outside I. Derived audit calculation from EPJC 84:1226 (2024), p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w; convention flrwCoordinateRicci. k is a constant real parameter. Stationary a\_prime=0 allowed. D\>0 separately required for +---. No complete Ricci/Einstein, covariance, matter closure, physical clock/units identification or empirical validation. Candidate pending independent reviews and coordinator admission.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.FLRWRegularity

/-!
Derived coordinate result from Petit, Margnat, Zejli, EPJC 84:1226 (2024),
p.16 (92a), DOI 10.1140/epjc/s10052-024-13569-w. PDF SHA256
40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
The Ricci convention is flrwCoordinateRicci, with coordinates (x0,u,theta,phi).
R22 is derived by this audit, not printed in (92a). No isotropy of Ricci,
curvature identity, ODE or matter equation is assumed; a'=0 is allowed.
The scalar fragment below is preserved from the reviewed handoff, with its
own algebraic scope. The differential bridge is established separately.
-/

set_option maxHeartbeats 2000000
namespace JanusAudit
open Filter Topology

noncomputable def flrwRicci22Expansion (a v w u k s c : ℝ) : ℝ :=
  (v*v+a*w)*u^2 + (-1+3*k*u^2) - ((-s*s-c*c)/s^2)
  + (3*(v/a)*(a*v*u^2) + (k*u/(1-k*u^2)+2/u)*(-u*(1-k*u^2)))
  - (2*(v/a)*(a*v*u^2) + 2*(1/u)*(-u*(1-k*u^2)) + (c/s)^2)

/-- Scalar algebra only; no differentiation is asserted by this lemma. -/
theorem flrw_ricci22_expansion_eq (a v w u k s c : ℝ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hs : s ≠ 0)
    (hD : 1-k*u^2 ≠ 0) :
    flrwRicci22Expansion a v w u k s c =
      u^2*(a*w+2*v^2+2*k) := by
  unfold flrwRicci22Expansion
  field_simp [ha, hu, hs, hD]
  ring

/-- Totalized scalar expression at D=0, outside the regular metric chart.
This does not assert a geometric counterexample. -/
theorem flrw_ricci22_expansion_degenerate :
    (1-(1:ℝ)*(1:ℝ)^2)=0 ∧
    flrwRicci22Expansion 1 0 0 1 1 1 0 = 3 ∧
    flrwRicci22Expansion 1 0 0 1 1 1 0 ≠ (1:ℝ)^2*(1*0+2*0^2+2*1) := by
  norm_num [flrwRicci22Expansion]

/-- Actual time derivative of Gamma^0_22. -/
theorem flrw_gamma022_hasDerivAt (a : ℝ → ℝ) (x v w u : ℝ)
    (ha : HasDerivAt a v x) (hv : HasDerivAt (deriv a) w x) :
    HasDerivAt (fun t => a t * deriv a t * u^2) ((v*v+a x*w)*u^2) x := by
  convert (ha.mul hv).mul_const (u^2) using 1
  simp only [ha.deriv]

/-- Actual radial derivative of Gamma^1_22; polynomial, even at D=0. -/
theorem flrw_gamma122_hasDerivAt (k u : ℝ) :
    HasDerivAt (fun z : ℝ => -z*(1-k*z^2)) (-1+3*k*u^2) u := by
  convert (hasDerivAt_id u).neg.mul
    (((hasDerivAt_id u).pow 2).const_mul k |>.const_sub 1) using 1
  dsimp
  ring

/-- Actual angular derivative of Gamma^3_23; sine is differentiated. -/
theorem flrw_gamma323_hasDerivAt (theta : ℝ) (hs : Real.sin theta ≠ 0) :
    HasDerivAt (fun z => Real.cos z / Real.sin z)
      ((-Real.sin theta * Real.sin theta - Real.cos theta * Real.cos theta) /
        (Real.sin theta)^2) theta := by
  exact (Real.hasDerivAt_cos theta).div (Real.hasDerivAt_sin theta) hs

/-- First (unsigned) derivative sum in R22. -/
theorem flrw_ricci22_derivative_sum (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ)
    (v w : ℝ) (ha : HasDerivAt a v (p 0)) (hv : HasDerivAt (deriv a) w (p 0)) :
    (∑ i : Fin 4, flrwPartial (fun q => flrwGammaField a k q i 2 2) p i) =
      (v*v+a (p 0)*w)*(p 1)^2 + (-1+3*k*(p 1)^2) := by
  have ht := (flrw_gamma022_hasDerivAt a (p 0) v w (p 1) ha hv).deriv
  have hr := (flrw_gamma122_hasDerivAt k (p 1)).deriv
  simp only [neg_mul, deriv.neg] at hr
  simp [flrwPartial, flrwGammaField, flrwGamma, Fin.sum_univ_succ,
    Function.update, ht, hr]

/-- Second unsigned derivative sum; the Ricci convention subtracts it. -/
theorem flrw_ricci22_trace_derivative (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ)
    (hs : Real.sin (p 2) ≠ 0) :
    (∑ i : Fin 4, flrwPartial (fun q => flrwGammaField a k q i 2 i) p 2) =
      (-Real.sin (p 2)*Real.sin (p 2)-Real.cos (p 2)*Real.cos (p 2)) /
        (Real.sin (p 2))^2 := by
  have hc := (flrw_gamma323_hasDerivAt (p 2) hs).deriv
  simpa [flrwPartial, flrwGammaField, flrwGamma, Fin.sum_univ_succ,
    Function.update] using hc

/-- First quadratic sum, kept before denominator cancellation. -/
theorem flrw_ricci22_product_sum (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      flrwGammaField a k p i i j * flrwGammaField a k p j 2 2) =
    3*(deriv a (p 0)/a (p 0))*(a (p 0)*deriv a (p 0)*(p 1)^2) +
      (k*(p 1)/(1-k*(p 1)^2)+2/(p 1))*(-(p 1)*(1-k*(p 1)^2)) := by
  simp [flrwGammaField, flrwGamma, Fin.sum_univ_succ]
  ring

/-- Second unsigned quadratic sum; the Ricci convention subtracts it. -/
theorem flrw_ricci22_cross_sum (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      flrwGammaField a k p i 2 j * flrwGammaField a k p j 2 i) =
    2*(deriv a (p 0)/a (p 0))*(a (p 0)*deriv a (p 0)*(p 1)^2) +
      2*(1/(p 1))*(-(p 1)*(1-k*(p 1)^2)) +
      (Real.cos (p 2)/Real.sin (p 2))^2 := by
  simp [flrwGammaField, flrwGamma, Fin.sum_univ_succ]
  ring

/-- Differential contraction equals the preserved scalar intermediate. -/
theorem flrw_ricci22_eq_expansion (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ)
    (v w : ℝ) (ha : HasDerivAt a v (p 0)) (hv : HasDerivAt (deriv a) w (p 0))
    (hs : Real.sin (p 2) ≠ 0) :
    flrwCoordinateRicci a k p 2 2 =
      flrwRicci22Expansion (a (p 0)) v w (p 1) k (Real.sin (p 2)) (Real.cos (p 2)) := by
  unfold flrwCoordinateRicci
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [flrw_ricci22_derivative_sum a k p v w ha hv,
    flrw_ricci22_trace_derivative a k p hs,
    flrw_ricci22_product_sum, flrw_ricci22_cross_sum, ha.deriv]
  unfold flrwRicci22Expansion
  ring

/-- Coordinate R22 with the corrected regular domain; no division by a'. -/
theorem flrw_ricci22 (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) (v w : ℝ)
    (ha : HasDerivAt a v (p 0)) (hv : HasDerivAt (deriv a) w (p 0))
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    flrwCoordinateRicci a k p 2 2 = (a (p 0)*w+2*v^2+2*k)*(p 1)^2 := by
  rw [flrw_ricci22_eq_expansion a k p v w ha hv hs,
    flrw_ricci22_expansion_eq _ _ _ _ _ _ _ ha0 hu hs hD]
  ring

/-- R22 from the metric under explicit regular neighbourhood data. -/
theorem flrw_metric_ricci22 (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) (v w : ℝ)
    (hreg : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ a (q 0) ∧ a (q 0) ≠ 0 ∧
      q 1 ≠ 0 ∧ Real.sin (q 2) ≠ 0 ∧ 1-k*(q 1)^2 ≠ 0)
    (ha : HasDerivAt a v (p 0)) (hv : HasDerivAt (deriv a) w (p 0)) :
    flrwRicciFromMetric a k p 2 2 = (a (p 0)*w+2*v^2+2*k)*(p 1)^2 := by
  rw [flrw_ricci_from_metric_eq a k p hreg]
  have h := hreg.self_of_nhds
  exact flrw_ricci22 a k p v w ha hv h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- Final local C2 corollary. Lorentzian +--- interpretation additionally needs D>0.
No regularity outside I, full Ricci/Einstein, matter closure or empirical claim. -/
theorem flrw_metric_ricci22_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    flrwRicciFromMetric a k p 2 2 =
      (a (p 0)*deriv (deriv a) (p 0)+2*(deriv a (p 0))^2+2*k)*(p 1)^2 := by
  have hd : DifferentiableOn ℝ a (Set.Ioo l r) := haC2.differentiableOn (by norm_num)
  have hderC1 : ContDiffOn ℝ 1 (deriv a) (Set.Ioo l r) :=
    haC2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hI : Set.Ioo l r ∈ 𝓝 (p 0) := isOpen_Ioo.mem_nhds hp
  exact flrw_metric_ricci22 a k p (deriv a (p 0)) (deriv (deriv a) (p 0))
    (flrw_regular_nhds_of_differentiableOn_Ioo a k l r p hd hp ha0 hu hs hD)
    (hd.differentiableAt hI).hasDerivAt
    ((hderC1.differentiableOn (by norm_num)).differentiableAt hI).hasDerivAt

end JanusAudit
````
