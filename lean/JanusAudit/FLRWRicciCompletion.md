# JanusAudit/FLRWRicciCompletion — source et preuves en Markdown

[Source Lean](FLRWRicciCompletion.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `ee99a20e9f353f94074c1974942d4e1ffacb5691e9c42b2ff26c1397bea73eb1`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `JanusAudit.flrw_ricci_offDiagonal`
- `JanusAudit.flrw_ricci33`
- `JanusAudit.flrw_metric_ricci_matrix_of_contDiffOn_Ioo`

## Portée enregistrée

All twelve off-diagonal entries of flrwCoordinateRicci vanish by expansion of the connection and actual coordinate partial derivatives. No differentiability hypothesis is required for the table identity with totalized derivatives/division; geometric interpretation only after the regular-neighbourhood metric bridge. Audit derivation from EPJC 84:1226 (2024), p.16 (92a), not printed as Ricci in the source. Necessary step towards p.17 (97); NOT a Bianchi proof or new formula coverage. Signature +--- additionally requires D\>0. No Einstein contraction, divergence, matter equation, separate conservation, covariance or empirical validation. Candidate awaiting two independent reviews and coordinator admission.

R33=(a\*w+2\*v^2+2\*k)\*u^2\*sin(theta)^2 derived from the coordinate connection, with HasDerivAt a v, HasDerivAt (deriv a) w at x0; a(x0), u, sin(theta), D=1-k\*u^2 nonzero. Angular derivatives are included. No division by a prime. Audit derivation from EPJC 84:1226 (2024), p.16 (92a), not printed as Ricci in the source. Necessary step towards p.17 (97); NOT a Bianchi proof or new formula coverage. Signature +--- additionally requires D\>0. No Einstein contraction, divergence, matter equation, separate conservation, covariance or empirical validation. Candidate awaiting two independent reviews and coordinator admission.

Full Ricci from the metric equals diag(-3\*a\_second/a, K/D, K\*u^2, K\*u^2\*sin(theta)^2), K=a\*a\_second+2\*a\_prime^2+2\*k. Requires a C2 on I=(l,r), x0 in I, and a(x0),u,sin(theta),D nonzero at the point. The regular neighbourhood is derived. Reuses existing 00/11/22 proofs and computes 33 and off-diagonal entries. Audit derivation from EPJC 84:1226 (2024), p.16 (92a), not printed as Ricci in the source. Necessary step towards p.17 (97); NOT a Bianchi proof or new formula coverage. Signature +--- additionally requires D\>0. No Einstein contraction, divergence, matter equation, separate conservation, covariance or empirical validation. Candidate awaiting two independent reviews and coordinator admission.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.FLRWRicci22

/-!
Necessary curvature step towards eq-2024-bianchi, not a proof of Bianchi.
Source: Petit, Margnat, Zejli, EPJC 84:1226 (2024), p.16 (92a);
target identity p.17 (97), DOI 10.1140/epjc/s10052-024-13569-w.
Publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
The Ricci formulas below are audit derivations, not printed source equations.
Coordinates (x0,u,theta,phi), Ricci convention flrwRicciFromMetric.
No isotropy of Ricci, field equation, conservation or nonzero a' is assumed.
Nonzero D suffices algebraically; signature +--- additionally requires D>0.
-/

set_option maxHeartbeats 2000000
namespace JanusAudit
open Filter Topology

/-- All twelve off-diagonal contractions of the explicit connection vanish.
This table identity alone has no geometric meaning outside the regular chart. -/
theorem flrw_ricci_offDiagonal (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ)
    (m n : Fin 4) (hmn : m ≠ n) :
    flrwCoordinateRicci a k p m n = 0 := by
  fin_cases m <;> fin_cases n <;>
    simp_all [flrwCoordinateRicci, flrwPartial, flrwGammaField, flrwGamma,
      Fin.sum_univ_succ, Fin.succ, Function.update] <;> ring

/-- The azimuthal component is differentiated directly, including sin(theta).
No angular coordinate is frozen before differentiating the connection. -/
theorem flrw_ricci33 (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) (v w : ℝ)
    (ha : HasDerivAt a v (p 0)) (hv : HasDerivAt (deriv a) w (p 0))
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    flrwCoordinateRicci a k p 3 3 =
      (a (p 0)*w+2*v^2+2*k)*(p 1)^2*(Real.sin (p 2))^2 := by
  have ht := (ha.mul hv).deriv
  have hr := (flrw_gamma122_hasDerivAt k (p 1)).deriv
  have hsder := ((Real.hasDerivAt_sin (p 2)).neg.mul
    (Real.hasDerivAt_cos (p 2))).deriv
  simp only [neg_mul, deriv.neg] at hr hsder
  have hrpos : deriv (fun z : ℝ => z*(1-k*z^2)) (p 1) = 1-3*k*(p 1)^2 := by
    linarith [hr]
  simp [flrwCoordinateRicci, flrwPartial, flrwGammaField, flrwGamma,
    Fin.sum_univ_succ, Function.update]
  rw [ht, hrpos, hsder, ha.deriv]
  field_simp [ha0, hu, hs, hD]
  ring

/-- Full Ricci tensor from the metric, with C2 on an open time interval.
The off-diagonal zeros and R33 are computed; the other three entries reuse
their existing proofs. This is a prerequisite, not the Einstein divergence. -/
theorem flrw_metric_ricci_matrix_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    flrwRicciFromMetric a k p = Matrix.diagonal
      ![-3*deriv (deriv a) (p 0)/a (p 0),
        (a (p 0)*deriv (deriv a) (p 0)+2*(deriv a (p 0))^2+2*k)/(1-k*(p 1)^2),
        (a (p 0)*deriv (deriv a) (p 0)+2*(deriv a (p 0))^2+2*k)*(p 1)^2,
        (a (p 0)*deriv (deriv a) (p 0)+2*(deriv a (p 0))^2+2*k)*(p 1)^2*
          (Real.sin (p 2))^2] := by
  have hd : DifferentiableOn ℝ a (Set.Ioo l r) := haC2.differentiableOn (by norm_num)
  have hderC1 : ContDiffOn ℝ 1 (deriv a) (Set.Ioo l r) :=
    haC2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hI : Set.Ioo l r ∈ 𝓝 (p 0) := isOpen_Ioo.mem_nhds hp
  have hreg := flrw_regular_nhds_of_differentiableOn_Ioo a k l r p hd hp ha0 hu hs hD
  have h00 := flrw_metric_ricci00_of_contDiffOn_Ioo a k l r p haC2 hp ha0 hu hs hD
  have h11 := flrw_metric_ricci11_of_contDiffOn_Ioo a k l r p haC2 hp ha0 hu hs hD
  have h22 := flrw_metric_ricci22_of_contDiffOn_Ioo a k l r p haC2 hp ha0 hu hs hD
  have h33 : flrwRicciFromMetric a k p 3 3 =
      (a (p 0)*deriv (deriv a) (p 0)+2*(deriv a (p 0))^2+2*k)*(p 1)^2*
        (Real.sin (p 2))^2 := by
    rw [flrw_ricci_from_metric_eq a k p hreg]
    exact flrw_ricci33 a k p _ _ (hd.differentiableAt hI).hasDerivAt
      ((hderC1.differentiableOn (by norm_num)).differentiableAt hI).hasDerivAt
      ha0 hu hs hD
  have hoff (m n : Fin 4) (hmn : m ≠ n) : flrwRicciFromMetric a k p m n = 0 := by
    rw [flrw_ricci_from_metric_eq a k p hreg]
    exact flrw_ricci_offDiagonal a k p m n hmn
  funext m n
  by_cases hmn : m = n
  · subst n
    fin_cases m
    · simpa [Matrix.diagonal] using h00
    · simpa [Matrix.diagonal] using h11
    · simpa [Matrix.diagonal] using h22
    · simpa [Matrix.diagonal] using h33
  · simp [Matrix.diagonal, hmn, hoff m n hmn]

end JanusAudit
````
