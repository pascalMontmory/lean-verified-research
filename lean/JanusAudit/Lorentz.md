# JanusAudit/Lorentz — source et preuves en Markdown

[Source Lean](Lorentz.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `a8964529fdb9ad1ff28f73e4e99518d1633d893ddbf336686ddec88ce277a730`.
- Déclarations de ce fichier dans le catalogue : **8**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.timeReversal_det`
- `JanusAudit.spacetimeReversal_det`
- `JanusAudit.timeReversal_preserves`
- `JanusAudit.spacetimeReversal_preserves`
- `JanusAudit.timeReversal_not_printedLorT`
- `JanusAudit.spacetimeReversal_not_printedLorST`
- `JanusAudit.timeReversal_in_printedLorST`
- `JanusAudit.spacetimeReversal_in_printedLorT`

## Portée enregistrée

Exact real 4x4 matrix calculations and incompatibility of representatives (16) with the printed determinant signs. No conclusion about field equations.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
Source: Petit et al., EPJC 84:1226 (2024), DOI 10.1140/epjc/s10052-024-13569-w,
page 4, definitions of Lor_t and Lor_st and displayed equation (16).
These are exact matrix calculations, not a test of the field equations.
The printed determinant signs and the displayed representatives disagree.
-/

namespace JanusAudit

abbrev Matrix4 := Matrix (Fin 4) (Fin 4) ℝ

def minkowskiMetric : Matrix4 := Matrix.diagonal ![1, -1, -1, -1]

def timeReversal : Matrix4 := Matrix.diagonal ![-1, 1, 1, 1]

def spacetimeReversal : Matrix4 := Matrix.diagonal ![-1, -1, -1, -1]

def PreservesMinkowski (m : Matrix4) : Prop :=
  m.transpose * minkowskiMetric * m = minkowskiMetric

/-- Literal determinant/time-orientation conditions printed for Lor_t, page 4. -/
def PrintedLorT (m : Matrix4) : Prop :=
  PreservesMinkowski m ∧ m.det = 1 ∧ m 0 0 ≤ -1

/-- Literal determinant/time-orientation conditions printed for Lor_st, page 4. -/
def PrintedLorST (m : Matrix4) : Prop :=
  PreservesMinkowski m ∧ m.det = -1 ∧ m 0 0 ≤ -1

theorem timeReversal_det : timeReversal.det = -1 := by
  norm_num [timeReversal, Matrix.det_diagonal, Fin.prod_univ_succ]

theorem spacetimeReversal_det : spacetimeReversal.det = 1 := by
  norm_num [spacetimeReversal, Matrix.det_diagonal, Fin.prod_univ_succ]

theorem timeReversal_preserves : PreservesMinkowski timeReversal := by
  unfold PreservesMinkowski timeReversal minkowskiMetric
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num

theorem spacetimeReversal_preserves : PreservesMinkowski spacetimeReversal := by
  unfold PreservesMinkowski spacetimeReversal minkowskiMetric
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num

theorem timeReversal_not_printedLorT : ¬ PrintedLorT timeReversal := by
  intro h
  have hdet := h.2.1
  rw [timeReversal_det] at hdet
  norm_num at hdet

theorem spacetimeReversal_not_printedLorST : ¬ PrintedLorST spacetimeReversal := by
  intro h
  have hdet := h.2.1
  rw [spacetimeReversal_det] at hdet
  norm_num at hdet

/-- The printed conditions actually place the displayed time reversal in Lor_st. -/
theorem timeReversal_in_printedLorST : PrintedLorST timeReversal := by
  refine ⟨timeReversal_preserves, timeReversal_det, ?_⟩
  norm_num [timeReversal, Matrix.diagonal_apply]

/-- The printed conditions actually place the displayed spacetime reversal in Lor_t. -/
theorem spacetimeReversal_in_printedLorT : PrintedLorT spacetimeReversal := by
  refine ⟨spacetimeReversal_preserves, spacetimeReversal_det, ?_⟩
  norm_num [spacetimeReversal, Matrix.diagonal_apply]

end JanusAudit
````
