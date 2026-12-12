# PRNG/MomentReduction — source et preuves en Markdown

[Source Lean](MomentReduction.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `80726f89e579819512bf1502f08d6bfcff52919a937bbb76fb02224577c85734`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `PRNG.MomentReduction.relative_variance_reduction`
- `PRNG.MomentReduction.sample_variance_moment_reduction`
- `PRNG.MomentReduction.variance_second_moment`

## Portée enregistrée

Exact second-moment identity and reduction of sample-variance and kurtosis formulas from stated joint moment identities. The derivation of those identities from IID replicates is not included.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.FiniteLaw
import Mathlib.Tactic.FieldSimp

/-! TACM 2.0 T11: algebraic reduction from stated moment identities.
The IID derivation of those identities is NOT formalized in this module.
This boundary is explicit in the theorem parameters, not a new axiom. -/
namespace PRNG.MomentReduction
open FiniteLaw

theorem variance_second_moment {α : Type*} [Fintype α] (μ : Law α) (f : α → ℝ) :
    variance μ f = expectation μ (fun x => (f x)^2) - (expectation μ f)^2 := by
  have h := mse_bias_variance μ f 0
  simpa using (by nlinarith : variance μ f =
    expectation μ (fun x => (f x-0)^2) - (expectation μ f-0)^2)

theorem sample_variance_moment_reduction {α : Type*} [Fintype α]
    (μ : Law α) (A B : α → ℝ) (R v m4 : ℝ) (hR : 1 < R)
    (hA : expectation μ A = R*v)
    (hB2 : expectation μ (fun x => (B x)^2) = R*v)
    (hA2 : expectation μ (fun x => (A x)^2) = R*m4+R*(R-1)*v^2)
    (hAB : expectation μ (fun x => A x*(B x)^2) = R*m4+R*(R-1)*v^2)
    (hB4 : expectation μ (fun x => (B x)^4) = R*m4+3*R*(R-1)*v^2) :
    variance μ (fun x => (A x-(B x)^2/R)/(R-1)) =
      (m4-(R-3)/(R-1)*v^2)/R := by
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R-1 ≠ 0 := by linarith
  have he : expectation μ (fun x => (A x-(B x)^2/R)/(R-1)) = v := by
    have hf : (fun x => (A x-(B x)^2/R)/(R-1)) =
        (fun x => (1/(R-1))*A x + (-1/(R*(R-1)))*(B x)^2) := by
      funext x
      field_simp
      ring
    rw [hf, expectation_add, expectation_smul, expectation_smul, hA, hB2]
    field_simp
    ring
  rw [variance_second_moment, he]
  have hf : (fun x => ((A x-(B x)^2/R)/(R-1))^2) =
      (fun x => (1/(R-1)^2)*(A x)^2 +
        (-2/(R*(R-1)^2))*(A x*(B x)^2) +
        (1/(R^2*(R-1)^2))*(B x)^4) := by
    funext x
    field_simp
    ring
  rw [hf, expectation_add, expectation_add, expectation_smul,
    expectation_smul, expectation_smul, hA2, hAB, hB4]
  field_simp
  ring

theorem relative_variance_reduction (R N v κ : ℝ)
    (hR : R ≠ 0) (hR1 : R-1 ≠ 0) (hN : N ≠ 0) (hv : v ≠ 0) :
    ((v^2*(3+(κ-3)/N) - (R-3)/(R-1)*v^2)/R)/v^2 =
      2/(R-1)+(κ-3)/(R*N) := by
  field_simp
  ring

end PRNG.MomentReduction
````
