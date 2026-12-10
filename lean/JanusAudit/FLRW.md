# JanusAudit/FLRW — source et preuves en Markdown

[Source Lean](FLRW.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `a701a0899664b6fd35b22a8adaf285198503893caae65dbb00ca198fa391986b`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `JanusAudit.flrw_determinant`
- `JanusAudit.flrw_regular_counterexample`
- `JanusAudit.flrw_determinant_ratio`

## Portée enregistrée

Coordinate determinant of (92a), regular counterexample to (93), and cancellation in a ratio when spatial coordinates and curvature coincide. The scalar s represents sin(theta). No ODE derivation or empirical assertion.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Source: Petit et al., EPJC 84:1226 (2024), p. 16, equations (92a) and (93).
The scalar s stands for sin(theta); no derivative or tensor equation is assumed.
Matrix components are in the printed coordinate basis (x^0, u, theta, phi).
-/

namespace JanusAudit

noncomputable def flrwMetric (a u k s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -(a ^ 2) / (1 - k * u ^ 2),
    -(a ^ 2) * u ^ 2, -(a ^ 2) * u ^ 2 * s ^ 2]

/-- Exact determinant of the coordinate matrix transcribed from (92a). -/
theorem flrw_determinant (a u k s : ℝ) :
    (flrwMetric a u k s).det = -(a ^ 6 * u ^ 4 * s ^ 2) / (1 - k * u ^ 2) := by
  simp [flrwMetric, Matrix.det_diagonal, Fin.prod_univ_succ]
  ring

/-- A regular chart point with a=1, u=2, k=-1, sin(theta)=1. -/
theorem flrw_regular_counterexample :
    1 - (-1 : ℝ) * (2 : ℝ) ^ 2 ≠ 0 ∧
    (flrwMetric 1 2 (-1) 1).det = -(16 / 5 : ℝ) ∧
    (flrwMetric 1 2 (-1) 1).det ≠ -(1 : ℝ) ^ 6 * (1 : ℝ) ^ 2 := by
  norm_num [flrw_determinant]

/-- The omitted coordinate factor cancels in a ratio with common u,k,s.
This bounds the consequence of the local discrepancy; it does not check the
square-root coupling, field equations, or an empirical cosmology. -/
theorem flrw_determinant_ratio (a b u k s : ℝ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hs : s ≠ 0) (hchart : 1 - k * u ^ 2 ≠ 0) :
    (flrwMetric b u k s).det / (flrwMetric a u k s).det = (b / a) ^ 6 := by
  rw [flrw_determinant, flrw_determinant]
  field_simp [ha, hu, hs, hchart]
  ring

end JanusAudit
````
