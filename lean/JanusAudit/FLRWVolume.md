# JanusAudit/FLRWVolume — source et preuves en Markdown

[Source Lean](FLRWVolume.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `a31b3717d760010b99d0258c2e7852cdac50022271ae248a4cc9dce8e552f801`.
- Déclarations de ce fichier dans le catalogue : **6**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `JanusAudit.flrw_volume_factor_eq_abs_cube`
- `JanusAudit.flrw_volume_factor_pos`
- `JanusAudit.flrw_volume_factor_eq_cube`
- `JanusAudit.flrw_volume_opposite_sign_witness`
- `JanusAudit.flrw_volume_zero_witnesses`
- `JanusAudit.flrw_volume_distinct_curvature_witness`

## Portée enregistrée

Contract A: sqrt(abs(det M\_b)/abs(det M\_a))=abs(b/a)^3 under a,u,s,D=1-k\*u^2 nonzero, common coordinates and curvature. b may be zero. The factor is defined from determinants. Derived from determinant matrices of (92a-b), EPJC 84:1226 (2024), p.16; scalar factor only of (90), common curvature as in (95). s=sin(theta). D\>0 is additionally required for +---. Printed discrepancy (93) preserved. No complete field equations, conservation, matter closure, clocks or empirical validation. Candidate pending final reviews and coordinator admission.

Contract B: under A and b nonzero, the factor is strictly positive. Derived from determinant matrices of (92a-b), EPJC 84:1226 (2024), p.16; scalar factor only of (90), common curvature as in (95). s=sin(theta). D\>0 is additionally required for +---. Printed discrepancy (93) preserved. No complete field equations, conservation, matter closure, clocks or empirical validation. Candidate pending final reviews and coordinator admission.

Contract C: under a,b positive and u,s,D nonzero, the factor equals (b/a)^3; positivity follows separately from B. Derived from determinant matrices of (92a-b), EPJC 84:1226 (2024), p.16; scalar factor only of (90), common curvature as in (95). s=sin(theta). D\>0 is additionally required for +---. Printed discrepancy (93) preserved. No complete field equations, conservation, matter closure, clocks or empirical validation. Candidate pending final reviews and coordinator admission.

Exact regular witness a=1,b=-1,u=s=1,k=0: factor=1 but signed cube=-1. Algebraic sign extension, not positive-scale physical ansatz. Derived from determinant matrices of (92a-b), EPJC 84:1226 (2024), p.16; scalar factor only of (90), common curvature as in (95). s=sin(theta). D\>0 is additionally required for +---. Printed discrepancy (93) preserved. No complete field equations, conservation, matter closure, clocks or empirical validation. Candidate pending final reviews and coordinator admission.

Exact witnesses: a=u=s=1,k=0,b=0 gives factor=0; a=b=s=1,k=0,u=0 gives factor=0 though scale cube=1. Zero scales or u are outside nondegenerate metric interpretation; totalized division only. Derived from determinant matrices of (92a-b), EPJC 84:1226 (2024), p.16; scalar factor only of (90), common curvature as in (95). s=sin(theta). D\>0 is additionally required for +---. Printed discrepancy (93) preserved. No complete field equations, conservation, matter closure, clocks or empirical validation. Candidate pending final reviews and coordinator admission.

Exact regular witness a=b=u=s=1,k=0,kbar=-1: absolute determinant quotient=1/2, unlike the sixth power 1. Shows common curvature cannot simply be dropped. Derived from determinant matrices of (92a-b), EPJC 84:1226 (2024), p.16; scalar factor only of (90), common curvature as in (95). s=sin(theta). D\>0 is additionally required for +---. Printed discrepancy (93) preserved. No complete field equations, conservation, matter closure, clocks or empirical validation. Candidate pending final reviews and coordinator admission.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.FLRW
import Mathlib.Data.Real.Sqrt

/-!
EPJC 84:1226 (2024), DOI 10.1140/epjc/s10052-024-13569-w, p.16:
the scalar factor in (90), calculated from (92a-b), with common curvature
(as in (95)). Here b denotes the barred scale and s denotes sin(theta).
The factor is defined from determinants, not from the claimed cubic reduction.
The printed determinants (93) are not used; their discrepancy is preserved in
FLRW.lean. Results are pointwise real matrix algebra. D != 0 suffices for the
identities; D > 0 and nonzero scales are needed for two metrics of signature
+---. No field equation, material conservation, clock identification or
empirical validation is established. Contract A includes b = 0 algebraically.
-/

namespace JanusAudit

/-- Principal square root of the absolute determinant quotient in (90).
Common u,k,s implement the restricted pair of metrics (92a-b). -/
noncomputable def flrwVolumeFactor (a b u k s : ℝ) : ℝ :=
  Real.sqrt (|(flrwMetric b u k s).det| / |(flrwMetric a u k s).det|)

/-- Contract A: reduction on a regular denominator chart; b may vanish. -/
theorem flrw_volume_factor_eq_abs_cube (a b u k s : ℝ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hs : s ≠ 0) (hchart : 1 - k * u ^ 2 ≠ 0) :
    flrwVolumeFactor a b u k s = |b / a| ^ 3 := by
  unfold flrwVolumeFactor
  rw [← abs_div, flrw_determinant_ratio a b u k s ha hu hs hchart, abs_pow]
  have hpow : |b / a| ^ 6 = (|b / a| ^ 3) ^ 2 := by ring
  rw [hpow, Real.sqrt_sq (pow_nonneg (abs_nonneg (b / a)) 3)]

/-- Contract B: nonzero numerator scale makes the factor strictly positive. -/
theorem flrw_volume_factor_pos (a b u k s : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (hs : s ≠ 0)
    (hchart : 1 - k * u ^ 2 ≠ 0) :
    0 < flrwVolumeFactor a b u k s := by
  rw [flrw_volume_factor_eq_abs_cube a b u k s ha hu hs hchart]
  exact pow_pos (abs_pos.mpr (div_ne_zero hb ha)) 3

/-- Contract C: positive scales allow removal of the absolute value. -/
theorem flrw_volume_factor_eq_cube (a b u k s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : u ≠ 0) (hs : s ≠ 0)
    (hchart : 1 - k * u ^ 2 ≠ 0) :
    flrwVolumeFactor a b u k s = (b / a) ^ 3 := by
  rw [flrw_volume_factor_eq_abs_cube a b u k s (ne_of_gt ha) hu hs hchart,
    abs_of_pos (div_pos hb ha)]

/-- Exact sign witness: a negative scale cannot give a negative square root. -/
theorem flrw_volume_opposite_sign_witness :
    flrwVolumeFactor 1 (-1) 1 0 1 = 1 ∧
    flrwVolumeFactor 1 (-1) 1 0 1 ≠ ((-1 : ℝ) / 1) ^ 3 := by
  norm_num [flrwVolumeFactor, flrw_determinant]

/-- Exact boundary checks: zero numerator is allowed in A; u=0 is excluded.
The second value uses Lean's totalized division and is not metric geometry. -/
theorem flrw_volume_zero_witnesses :
    flrwVolumeFactor 1 0 1 0 1 = 0 ∧
    flrwVolumeFactor 1 1 0 0 1 = 0 ∧ (1 : ℝ) ^ 3 = 1 := by
  norm_num [flrwVolumeFactor, flrw_determinant]

/-- With different curvatures the absolute determinant quotient need not be 1,
even for equal positive scales and regular +--- coordinate matrices. -/
theorem flrw_volume_distinct_curvature_witness :
    |(flrwMetric 1 1 (-1) 1).det| / |(flrwMetric 1 1 0 1).det| = (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≠ ((1 : ℝ) / 1) ^ 6 := by
  norm_num [flrw_determinant]

end JanusAudit
````
