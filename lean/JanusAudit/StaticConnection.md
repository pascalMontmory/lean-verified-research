# JanusAudit/StaticConnection — source et preuves en Markdown

[Source Lean](StaticConnection.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `8e7f8c5d55477f58b1223d2eb9adf2ba718a5734ca5b06c05476e047bcb10464`.
- Déclarations de ce fichier dans le catalogue : **6**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.static_inverse_mul`
- `JanusAudit.static_christoffel_eq`
- `JanusAudit.static_metric_radial_hasDerivAt`
- `JanusAudit.static_metric_angular_hasDerivAt`
- `JanusAudit.static_metric_partial`
- `JanusAudit.static_connection_from_metric`

## Portée enregistrée

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. r!=0, s!=0; proves the displayed diagonal inverse times the unchanged metric equals identity.

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. r!=0, s!=0; computes all 64 connection coefficients from inverse and first-jet table. Actual derivative identification is proved separately.

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. HasDerivAt nu n r and lambda l r; proves every radial metric-entry derivative, without assuming jet values.

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. All real nu,lambda,r,theta; proves every angular metric-entry derivative using actual sine derivatives.

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. DifferentiableAt nu and lambda at r; all coordinate partials of the metric equal the first-jet table. Time and azimuth derivatives vanish.

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. Differentiability at r, r!=0, sin(theta)!=0; all connection entries computed directly from actual metric partial derivatives equal the evaluated table.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.StaticMetrics
import JanusAudit.FLRWLocal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
EPJC 84:1226 (2024), publisher PDF p.19 (110a), p.20 (116)-(117).
DOI 10.1140/epjc/s10052-024-13569-w; PDF SHA256
40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
Coordinates (x0,r,theta,phi), signature +---. Derived coordinate calculation,
not a formula printed in the article. Ricci convention is explicitly given
below. No field equation, coupling, matter identification or central condition.
The existing geometricMass integral is distinct and remains unchanged.
-/
set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false
namespace JanusAudit
open Filter Topology

noncomputable def staticInverse (nu lam r s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 / Real.exp nu, -1 / Real.exp lam, -1/r^2, -1/(r^2*s^2)]

noncomputable def staticJet (nu lam n l r s c : ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0, Matrix.diagonal ![Real.exp nu*n, -Real.exp lam*l, -2*r, -2*r*s^2],
    Matrix.diagonal ![0,0,0,-2*r^2*s*c], 0]

noncomputable def staticChristoffel (nu lam n l r s c : ℝ) (i j k : Fin 4) : ℝ :=
  (1/2:ℝ) * ∑ m : Fin 4, staticInverse nu lam r s i m *
    (staticJet nu lam n l r s c j m k + staticJet nu lam n l r s c k m j -
     staticJet nu lam n l r s c m j k)

noncomputable def staticGamma (nu lam n l r s c : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0,n/2,0,0], ![n/2,0,0,0], ![0,0,0,0], ![0,0,0,0]],
    ![![Real.exp nu*n/(2*Real.exp lam),0,0,0], ![0,l/2,0,0],
      ![0,0,-r/Real.exp lam,0], ![0,0,0,-r*s^2/Real.exp lam]],
    ![![0,0,0,0], ![0,0,1/r,0], ![0,1/r,0,0], ![0,0,0,-s*c]],
    ![![0,0,0,0], ![0,0,0,1/r], ![0,0,0,c/s], ![0,1/r,c/s,0]]]

theorem static_inverse_mul (nu lam r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    staticInverse nu lam r s * staticMetric nu lam r s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [staticInverse, staticMetric, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.diagonal, Matrix.one_apply] <;>
    (try field_simp [hr, hs, Real.exp_ne_zero])

theorem static_christoffel_eq (nu lam n l r s c : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    staticChristoffel nu lam n l r s c = staticGamma nu lam n l r s c := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [staticChristoffel, staticInverse, staticJet, staticGamma,
      Fin.sum_univ_succ, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail] <;>
    (try field_simp [hr, hs, Real.exp_ne_zero]) <;> ring

theorem static_metric_radial_hasDerivAt (nu lam : ℝ → ℝ) (r n l s : ℝ)
    (hn : HasDerivAt nu n r) (hl : HasDerivAt lam l r) (i j : Fin 4) :
    HasDerivAt (fun x => staticMetric (nu x) (lam x) x s i j)
      (staticJet (nu r) (lam r) n l r s 0 1 i j) r := by
  fin_cases i <;> fin_cases j <;>
    simp [staticMetric, staticJet, Matrix.diagonal] <;>
    try exact hasDerivAt_const _ _
  · exact hn.exp
  · convert hl.exp.neg using 1
  · convert ((hasDerivAt_id r).pow 2).neg using 1 <;> (try funext x) <;> dsimp <;> ring
  · convert (((hasDerivAt_id r).pow 2).neg.mul_const (s^2)) using 1 <;> (try funext x) <;> dsimp <;> ring

theorem static_metric_angular_hasDerivAt (nu lam r theta : ℝ) (i j : Fin 4) :
    HasDerivAt (fun t => staticMetric nu lam r (Real.sin t) i j)
      (staticJet nu lam 0 0 r (Real.sin theta) (Real.cos theta) 2 i j) theta := by
  fin_cases i <;> fin_cases j <;>
    simp [staticMetric, staticJet, Matrix.diagonal] <;>
    try exact hasDerivAt_const _ _
  convert ((Real.hasDerivAt_sin theta).pow 2).const_mul (-(r^2)) using 1 <;> (try funext x) <;> dsimp <;> ring

noncomputable def staticMetricField (nu lam : ℝ → ℝ) (p : Fin 4 → ℝ) :=
  staticMetric (nu (p 1)) (lam (p 1)) (p 1) (Real.sin (p 2))

theorem static_metric_partial (nu lam : ℝ → ℝ) (p : Fin 4 → ℝ)
    (hn : DifferentiableAt ℝ nu (p 1)) (hl : DifferentiableAt ℝ lam (p 1))
    (d i j : Fin 4) :
    flrwPartial (fun q => staticMetricField nu lam q i j) p d =
      staticJet (nu (p 1)) (lam (p 1)) (deriv nu (p 1)) (deriv lam (p 1))
        (p 1) (Real.sin (p 2)) (Real.cos (p 2)) d i j := by
  fin_cases d
  · simp [flrwPartial, staticMetricField, staticJet]
  · simpa [flrwPartial, staticMetricField, staticJet] using
      (static_metric_radial_hasDerivAt nu lam (p 1) _ _ (Real.sin (p 2))
        hn.hasDerivAt hl.hasDerivAt i j).deriv
  · simpa [flrwPartial, staticMetricField, staticJet] using
      (static_metric_angular_hasDerivAt (nu (p 1)) (lam (p 1)) (p 1) (p 2) i j).deriv
  · simp [flrwPartial, staticMetricField, staticJet]

noncomputable def staticConnection (nu lam : ℝ → ℝ) (p : Fin 4 → ℝ)
    (i j k : Fin 4) : ℝ :=
  (1/2:ℝ) * ∑ m : Fin 4, staticInverse (nu (p 1)) (lam (p 1)) (p 1)
    (Real.sin (p 2)) i m *
    (flrwPartial (fun q => staticMetricField nu lam q m k) p j +
     flrwPartial (fun q => staticMetricField nu lam q m j) p k -
     flrwPartial (fun q => staticMetricField nu lam q j k) p m)

noncomputable def staticGammaField (nu lam : ℝ → ℝ) (p : Fin 4 → ℝ) :=
  staticGamma (nu (p 1)) (lam (p 1)) (deriv nu (p 1)) (deriv lam (p 1))
    (p 1) (Real.sin (p 2)) (Real.cos (p 2))

theorem static_connection_from_metric (nu lam : ℝ → ℝ) (p : Fin 4 → ℝ)
    (hn : DifferentiableAt ℝ nu (p 1)) (hl : DifferentiableAt ℝ lam (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) :
    staticConnection nu lam p = staticGammaField nu lam p := by
  funext i j k
  unfold staticConnection
  simp_rw [static_metric_partial nu lam p hn hl]
  exact congrFun (congrFun (congrFun
    (static_christoffel_eq _ _ _ _ _ _ _ hr hs) i) j) k

end JanusAudit
````
