# JanusAudit/FLRWEinstein — source et preuves en Markdown

[Source Lean](FLRWEinstein.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `7321a76127c648408af8c783cc8ab6a04507085092d39ca83472f0cf478e3cf6`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `JanusAudit.flrw_scalar_from_metric_of_contDiffOn_Ioo`
- `JanusAudit.flrw_einstein_mixed_from_metric_of_contDiffOn_Ioo`
- `JanusAudit.flrw_einstein_mixed_eventuallyEq_of_contDiffOn_Ioo`

## Portée enregistrée

Actual double contraction of flrwRicciFromMetric with flrwInverse: R=-6\*(a\*a\_second+a\_prime^2+k)/a^2. No scalar curvature value is assumed. Derived prerequisite toward eq-2024-bianchi, EPJC 84:1226 (2024), p.16 (92a), p.17 (97); not a verification of (97). a C2 on I=(l,r), p0 in I, k constant real, a(p0),u,sin(theta),D=1-k\*u^2 nonzero. Ricci convention flrwRicciFromMetric. No condition a\_prime!=0, field equation, matter or conservation. Lorentzian +--- additionally requires D\>0; physical a\>0 is separate. No general covariance, barred-sector instantiation, separate conservation or empirical conclusion. Candidate and reuse applicability pending two fresh independent reviews.

All sixteen mixed Einstein entries obtained by raising the first Ricci index and subtracting half the proved scalar times Kronecker delta: diag(e,s,s,s), e=3\*(a\_prime^2+k)/a^2, s=(2\*a\*a\_second+a\_prime^2+k)/a^2. Isotropy and the diagonal values are conclusions. Derived prerequisite toward eq-2024-bianchi, EPJC 84:1226 (2024), p.16 (92a), p.17 (97); not a verification of (97). a C2 on I=(l,r), p0 in I, k constant real, a(p0),u,sin(theta),D=1-k\*u^2 nonzero. Ricci convention flrwRicciFromMetric. No condition a\_prime!=0, field equation, matter or conservation. Lorentzian +--- additionally requires D\>0; physical a\>0 is separate. No general covariance, barred-sector instantiation, separate conservation or empirical conclusion. Candidate and reuse applicability pending two fresh independent reviews.

Neighbourhood equality of the metric-derived mixed Einstein field and its proved isotropic diagonal, using continuity and the open time interval. Provides a valid premise for later partial-derivative transfer; no Einstein derivative or divergence is proved. Derived prerequisite toward eq-2024-bianchi, EPJC 84:1226 (2024), p.16 (92a), p.17 (97); not a verification of (97). a C2 on I=(l,r), p0 in I, k constant real, a(p0),u,sin(theta),D=1-k\*u^2 nonzero. Ricci convention flrwRicciFromMetric. No condition a\_prime!=0, field equation, matter or conservation. Lorentzian +--- additionally requires D\>0; physical a\>0 is separate. No general covariance, barred-sector instantiation, separate conservation or empirical conclusion. Candidate and reuse applicability pending two fresh independent reviews.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.FLRWRicciCompletion

/-!
Contraction prerequisite for eq-2024-bianchi, not a proof of its divergence.
Source: Petit, Margnat, Zejli, EPJC 84:1226 (2024), p.16 (92a), p.17 (97).
DOI 10.1140/epjc/s10052-024-13569-w; publisher PDF SHA256
40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
Coordinates (x0,u,theta,phi), Ricci sign inherited from flrwRicciFromMetric.
Scalar and mixed Einstein components are derived, not assumed or printed here.
C2 on an open interval suffices. Nonzero a,u,sin(theta),D are explicit;
Lorentzian +--- additionally requires D>0, and physical scales a>0.
No field equation, matter conservation or nonzero a' is used. Bianchi is not a premise.
-/

set_option maxHeartbeats 2000000
namespace JanusAudit
open Filter Topology

/-- Actual double contraction of the metric-derived covariant Ricci tensor. -/
noncomputable def flrwScalarFromMetric (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  ∑ m : Fin 4, ∑ n : Fin 4,
    flrwInverse (a (p 0)) (p 1) k (Real.sin (p 2)) m n * flrwRicciFromMetric a k p m n

/-- Raise the first index of Ricci and subtract half its trace times delta.
Neither isotropy nor the final diagonal entries occur in this definition. -/
noncomputable def flrwEinsteinMixedFromMetric
    (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun m n => (∑ j : Fin 4,
    flrwInverse (a (p 0)) (p 1) k (Real.sin (p 2)) m j * flrwRicciFromMetric a k p j n) -
    (1 / 2 : ℝ) * flrwScalarFromMetric a k p * (if m = n then 1 else 0)

/-- The scalar curvature is obtained by expanding the full contraction. -/
theorem flrw_scalar_from_metric_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    flrwScalarFromMetric a k p =
      -6*(a (p 0)*deriv (deriv a) (p 0)+(deriv a (p 0))^2+k)/(a (p 0))^2 := by
  unfold flrwScalarFromMetric
  rw [flrw_metric_ricci_matrix_of_contDiffOn_Ioo a k l r p haC2 hp ha0 hu hs hD]
  simp [flrwInverse, Matrix.diagonal, Fin.sum_univ_succ]
  field_simp [ha0, hu, hs, hD]
  ring

/-- All sixteen mixed Einstein entries, calculated from the metric. -/
theorem flrw_einstein_mixed_from_metric_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    flrwEinsteinMixedFromMetric a k p = Matrix.diagonal
      ![3*((deriv a (p 0))^2+k)/(a (p 0))^2,
        (2*a (p 0)*deriv (deriv a) (p 0)+(deriv a (p 0))^2+k)/(a (p 0))^2,
        (2*a (p 0)*deriv (deriv a) (p 0)+(deriv a (p 0))^2+k)/(a (p 0))^2,
        (2*a (p 0)*deriv (deriv a) (p 0)+(deriv a (p 0))^2+k)/(a (p 0))^2] := by
  unfold flrwEinsteinMixedFromMetric
  rw [flrw_scalar_from_metric_of_contDiffOn_Ioo a k l r p haC2 hp ha0 hu hs hD,
    flrw_metric_ricci_matrix_of_contDiffOn_Ioo a k l r p haC2 hp ha0 hu hs hD]
  funext m n
  fin_cases m <;> fin_cases n <;>
    simp [flrwInverse, Matrix.diagonal, Fin.sum_univ_succ] <;>
    field_simp [ha0, hu, hs, hD] <;> ring

/-- The identification holds on a neighbourhood, enabling later derivative
transfer. This theorem does not yet differentiate Einstein or prove Bianchi. -/
theorem flrw_einstein_mixed_eventuallyEq_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    (fun q => flrwEinsteinMixedFromMetric a k q) =ᶠ[𝓝 p]
      (fun q => Matrix.diagonal
        ![3*((deriv a (q 0))^2+k)/(a (q 0))^2,
          (2*a (q 0)*deriv (deriv a) (q 0)+(deriv a (q 0))^2+k)/(a (q 0))^2,
          (2*a (q 0)*deriv (deriv a) (q 0)+(deriv a (q 0))^2+k)/(a (q 0))^2,
          (2*a (q 0)*deriv (deriv a) (q 0)+(deriv a (q 0))^2+k)/(a (q 0))^2]) := by
  have hd : DifferentiableOn ℝ a (Set.Ioo l r) := haC2.differentiableOn (by norm_num)
  have hreg := flrw_regular_nhds_of_differentiableOn_Ioo a k l r p hd hp ha0 hu hs hD
  have htime : ∀ᶠ q : Fin 4 → ℝ in 𝓝 p, q 0 ∈ Set.Ioo l r :=
    (continuous_apply 0).continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hp)
  filter_upwards [hreg, htime] with q hq hqi
  exact flrw_einstein_mixed_from_metric_of_contDiffOn_Ioo a k l r q haC2 hqi
    hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2

end JanusAudit
````
