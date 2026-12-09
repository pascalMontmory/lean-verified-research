# JanusAudit/MomentumAction — source et preuves en Markdown

[Source Lean](MomentumAction.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `27760b60459d7cabfe0f7888ee1ff01fc6839ce2288b5da3c3dbf0cee0125b19`.
- Déclarations de ce fichier dans le catalogue : **6**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.momentum_transform`
- `JanusAudit.momentum_transform_of_congruence`
- `JanusAudit.timeReversal_momentum`
- `JanusAudit.momentum_transform_timeReversal`
- `JanusAudit.timeReversal_momentum_involutive`
- `JanusAudit.timeReversal_momentum_fixed_iff`

## Portée enregistrée

Derives the upper-right momentum block of g\*mu\*transpose(g), hence P\_prime=L\*P, from the printed congruence law. Real 4x4 L,M,M\_prime and four-vectors C,P,P\_prime; arbitrary translation C. The second theorem assumes equality of the complete transformed moment matrices, not its momentum consequence. Neither Lorentz preservation, invertibility nor antisymmetry of M is needed for this algebra. The published coadjoint identification and existence/structure of the transformed angular block are not established. No field equations, signed-mass formula (30), quantum time reversal, particle existence or empirical validation. Full fresh compilation, frozen-candidate checks and two independent final reviews remain required.

For the specific representative T=diag(-1,1,1,1), T\*(E,px,py,pz)=(-E,px,py,pz); the second theorem derives this from the full 5x5 congruence with C=0 and arbitrary real M. All real components, including zero energy and zero momentum. Not an assertion for every retrochronous Lorentz matrix; the generic L\_n in (27) must be identity to obtain this representative. No field equations, signed-mass formula (30), quantum time reversal, particle existence or empirical validation. Full fresh compilation, frozen-candidate checks and two independent final reviews remain required.

Derived domain/degeneracy obligations for (29): T\*(T\*P)=P and T\*P=P iff P(0)=0 for every real four-vector P. Spatial components unrestricted. No division, inverse, square root, mass shell or positive-energy restriction. No field equations, signed-mass formula (30), quantum time reversal, particle existence or empirical validation. Full fresh compilation, frozen-candidate checks and two independent final reviews remain required.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.Lorentz
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.RowCol

/-!
Source: src-2024-epjc, Petit--Margnat--Zejli, EPJC 84:1226 (2024),
DOI 10.1140/epjc/s10052-024-13569-w, PDF/printed p.5, (19)--(25), (29).
Publisher PDF SHA-256: 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.

Derive (25) by extracting the upper-right block of the published congruence
action (19),(22), rather than assuming P' = L P. The last homogeneous index
is Sum.inr (); the first four indices retain the order (E,px,py,pz).
The algebra works for arbitrary real M,L,C,P. Antisymmetry of M and the
Lorentz condition on L are needed for their published interpretation, not
for this block calculation. The identification with a coadjoint action is
not proved here. No claim about signed mass, particles, QFT, or field equations.
-/

namespace JanusAudit

open Matrix

abbrev MomentumVector := Fin 4 → ℝ
abbrev HomogeneousMatrix := Matrix (Fin 4 ⊕ Unit) (Fin 4 ⊕ Unit) ℝ

/-- Matrix g in (12),(22); the translation C is unrestricted. -/
def poincareBlock (L : Matrix4) (C : MomentumVector) : HomogeneousMatrix :=
  Matrix.fromBlocks L (Matrix.col C) 0 1

/-- Literal block placement in (20); no antisymmetry premise is hidden. -/
def momentBlock (M : Matrix4) (P : MomentumVector) : HomogeneousMatrix :=
  Matrix.fromBlocks M (-Matrix.col P) (Matrix.row P) 0

/-- The sign is fixed by the upper-right block -P in (20). -/
def momentumOfBlock (μ : HomogeneousMatrix) : MomentumVector :=
  fun i => -μ (Sum.inl i) (Sum.inr ())

/-- Published transformation (19),(22), before extracting the momentum. -/
def transformedMoment (L M : Matrix4) (C P : MomentumVector) : HomogeneousMatrix :=
  poincareBlock L C * momentBlock M P * (poincareBlock L C).transpose

/-- Equation (25), derived from (19),(20),(22), for every translation C. -/
theorem momentum_transform (L M : Matrix4) (C P : MomentumVector) :
    momentumOfBlock (transformedMoment L M C P) = L *ᵥ P := by
  funext i
  simp [momentumOfBlock, transformedMoment, poincareBlock, momentBlock,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]

/-- If the primed moments satisfy the published congruence law, their momentum
    necessarily satisfies (25). The conclusion is not an input hypothesis. -/
theorem momentum_transform_of_congruence (L M M' : Matrix4)
    (C P P' : MomentumVector)
    (h : momentBlock M' P' = transformedMoment L M C P) :
    P' = L *ᵥ P := by
  have hp := congrArg momentumOfBlock h
  rw [momentum_transform] at hp
  funext i
  have hi := congrFun hp i
  simpa [momentumOfBlock, momentBlock] using hi

/-- Equation (29): a calculation for the displayed representative, not every
    member of the retrochronous component. No energy sign is assumed. -/
theorem timeReversal_momentum (E px py pz : ℝ) :
    timeReversal *ᵥ ![E, px, py, pz] = ![-E, px, py, pz] := by
  funext i
  fin_cases i <;> simp [timeReversal, Matrix.mulVec_diagonal]

/-- Full chain (22) -> (25) -> (29), with the published C=0 specialization. -/
theorem momentum_transform_timeReversal (M : Matrix4) (E px py pz : ℝ) :
    momentumOfBlock (transformedMoment timeReversal M 0 ![E, px, py, pz]) =
      ![-E, px, py, pz] := by
  rw [momentum_transform, timeReversal_momentum]

/-- Time reversal is an involution, including the zero-energy case. -/
theorem timeReversal_momentum_involutive (P : MomentumVector) :
    timeReversal *ᵥ (timeReversal *ᵥ P) = P := by
  funext i
  fin_cases i <;> simp [timeReversal, Matrix.mulVec_diagonal]

/-- Exact fixed-point locus: E=0, with arbitrary spatial momentum. -/
theorem timeReversal_momentum_fixed_iff (P : MomentumVector) :
    timeReversal *ᵥ P = P ↔ P 0 = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [timeReversal, Matrix.mulVec_diagonal] at h0
    linarith
  · intro h
    funext i
    fin_cases i <;> simp [timeReversal, Matrix.mulVec_diagonal, h]

end JanusAudit
````
