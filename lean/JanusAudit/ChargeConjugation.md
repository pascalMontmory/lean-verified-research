# JanusAudit/ChargeConjugation — source et preuves en Markdown

[Source Lean](ChargeConjugation.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `ec2becb533016c1f9a4b2b2a76c45ea326e333b161bcaf0ed904243e9af0ab6e`.
- Déclarations de ce fichier dans le catalogue : **6**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `JanusAudit.charge_group_mul_generator`
- `JanusAudit.charge_generator_mul_group`
- `JanusAudit.charge_generator_conjugation`
- `JanusAudit.charge_coadjoint_component`
- `JanusAudit.charge_coadjoint_component_twice`
- `JanusAudit.charge_coadjoint_negative_fixed_iff`

## Portée enregistrée

Charge component of dual pullback by g\_inverse Z g, derived from the generator of (38) and block (43). Real matrices, mu=1 or -1, arbitrary translations, explicit left inverse h\*g=1, arbitrary real linear functional F. Charge q=F(E); neither q\_prime=mu\*q nor involutivity assumed. Twice applied transformation restores charge only; for mu=-1 the fixed charge is exactly zero. Ambient matrix-dual realization restricted to the charge line, not full Lorentz dual identification, quantization, Noether conservation or physical validation. Candidate awaiting fresh common compilation and two independent reviews.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.MomentumAction

/-!
Source: src-2024-epjc, EPJC 84:1226 (2024), PDF/printed p.6 (37),(38),
p.7 (43),(45), unique occurrences. Publisher PDF SHA-256:
40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.

Indices are (zeta, spacetime, homogeneous), as in (43),(44), not the
different ordering in (35). The generator is (38) with delta_phi=1,
omega=0 and gamma=0. The dual pairing is evaluation F(Z); charge is F(E).
Conjugation is exactly g_inverse * Z * g as in (37). We use an explicit
inverse witness, never the desired charge transformation as a premise.

The ambient matrix dual gives a concrete algebraic realization. Only its
restriction to the invariant one-dimensional charge-generator line is
used. No identification of the entire Lorentz Lie dual with (M,P,q),
quantization, Noether conservation or physical electric charge is proved.
-/

namespace JanusAudit

open Matrix

abbrev ChargeIndex := Unit ⊕ (Fin 4 ⊕ Unit)
abbrev ChargeMatrix := Matrix ChargeIndex ChargeIndex ℝ

/-- Literal block (43), including arbitrary translations phi and C. -/
def chargeGroupBlock (μ φ : ℝ) (L : Matrix4) (C : MomentumVector) : ChargeMatrix :=
  Matrix.fromBlocks (fun _ _ => μ)
    (Matrix.row (Sum.elim (fun _ => 0) (fun _ => φ))) 0 (poincareBlock L C)

/-- Pure fifth-coordinate translation from (38), with delta_phi=1. -/
def chargeGenerator : ChargeMatrix :=
  Matrix.fromBlocks 0
    (Matrix.row (Sum.elim (fun _ => 0) (fun _ => 1))) 0 0

/-- Left multiplication scales the generator; neither charge nor duality
    is assumed in this calculation. -/
theorem charge_group_mul_generator (μ φ : ℝ) (L : Matrix4) (C : MomentumVector) :
    chargeGroupBlock μ φ L C * chargeGenerator = μ • chargeGenerator := by
  ext i j
  rcases i with ⟨⟨⟩⟩ | (i | ⟨⟩) <;>
    rcases j with ⟨⟨⟩⟩ | (j | ⟨⟩) <;>
    simp [chargeGroupBlock, chargeGenerator, poincareBlock, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.row_apply]

/-- The homogeneous row of (43) fixes right multiplication of the generator. -/
theorem charge_generator_mul_group (μ φ : ℝ) (L : Matrix4) (C : MomentumVector) :
    chargeGenerator * chargeGroupBlock μ φ L C = chargeGenerator := by
  ext i j
  rcases i with ⟨⟨⟩⟩ | (i | ⟨⟩) <;>
    rcases j with ⟨⟨⟩⟩ | (j | ⟨⟩) <;>
    simp [chargeGroupBlock, chargeGenerator, poincareBlock, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.row_apply]

/-- Equation (37) on the charge direction of (38), for the group (43).
    h is a left inverse, a non-circular invertibility premise. -/
theorem charge_generator_conjugation (μ φ : ℝ) (L : Matrix4) (C : MomentumVector)
    (h : ChargeMatrix) (hinv : h * chargeGroupBlock μ φ L C = 1)
    (hμ : μ = 1 ∨ μ = -1) :
    h * chargeGenerator * chargeGroupBlock μ φ L C = μ • chargeGenerator := by
  have hs : μ * μ = 1 := by rcases hμ with rfl | rfl <;> norm_num
  have hg : chargeGroupBlock μ φ L C * (μ • chargeGenerator) = chargeGenerator := by
    rw [Matrix.mul_smul, charge_group_mul_generator, smul_smul, hs, one_smul]
  calc
    h * chargeGenerator * chargeGroupBlock μ φ L C =
        h * (chargeGroupBlock μ φ L C * (μ • chargeGenerator)) *
          chargeGroupBlock μ φ L C := by rw [hg]
    _ = μ • chargeGenerator := by
      rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.smul_mul,
        charge_generator_mul_group]

/-- Pullback by (37), before evaluating any component. -/
def chargeConjugationMap (g h : ChargeMatrix) : ChargeMatrix →ₗ[ℝ] ChargeMatrix where
  toFun Z := h * Z * g
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- The dual action uses evaluation, not a prescribed charge formula. -/
def chargeCoadjoint (g h : ChargeMatrix) (F : ChargeMatrix →ₗ[ℝ] ℝ) :
    ChargeMatrix →ₗ[ℝ] ℝ := F.comp (chargeConjugationMap g h)

/-- Coefficient dual to the delta_phi direction of (38). -/
def chargeComponent (F : ChargeMatrix →ₗ[ℝ] ℝ) : ℝ := F chargeGenerator

/-- Equation (45) derived from (37),(38),(43) and linear duality. -/
theorem charge_coadjoint_component (μ φ : ℝ) (L : Matrix4) (C : MomentumVector)
    (h : ChargeMatrix) (hinv : h * chargeGroupBlock μ φ L C = 1)
    (hμ : μ = 1 ∨ μ = -1) (F : ChargeMatrix →ₗ[ℝ] ℝ) :
    chargeComponent (chargeCoadjoint (chargeGroupBlock μ φ L C) h F) =
      μ * chargeComponent F := by
  change F (h * chargeGenerator * chargeGroupBlock μ φ L C) = μ * F chargeGenerator
  rw [charge_generator_conjugation μ φ L C h hinv hμ, F.map_smul]
  rfl

/-- Repeating the same group element twice restores the charge component.
    This does not assert involutivity of the full coadjoint transformation. -/
theorem charge_coadjoint_component_twice (μ φ : ℝ) (L : Matrix4) (C : MomentumVector)
    (h : ChargeMatrix) (hinv : h * chargeGroupBlock μ φ L C = 1)
    (hμ : μ = 1 ∨ μ = -1) (F : ChargeMatrix →ₗ[ℝ] ℝ) :
    chargeComponent (chargeCoadjoint (chargeGroupBlock μ φ L C) h
      (chargeCoadjoint (chargeGroupBlock μ φ L C) h F)) = chargeComponent F := by
  rw [charge_coadjoint_component μ φ L C h hinv hμ,
    charge_coadjoint_component μ φ L C h hinv hμ]
  rcases hμ with rfl | rfl <;> simp

/-- At mu=-1 the fixed charge is exactly zero; other moments remain arbitrary. -/
theorem charge_coadjoint_negative_fixed_iff (φ : ℝ) (L : Matrix4) (C : MomentumVector)
    (h : ChargeMatrix) (hinv : h * chargeGroupBlock (-1) φ L C = 1)
    (F : ChargeMatrix →ₗ[ℝ] ℝ) :
    chargeComponent (chargeCoadjoint (chargeGroupBlock (-1) φ L C) h F) =
      chargeComponent F ↔ chargeComponent F = 0 := by
  rw [charge_coadjoint_component (-1) φ L C h hinv (Or.inr rfl)]
  constructor <;> intro heq <;> linarith

end JanusAudit
````
