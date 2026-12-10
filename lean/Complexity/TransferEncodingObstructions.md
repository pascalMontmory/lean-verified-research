# Complexity/TransferEncodingObstructions — source et preuves en Markdown

[Source Lean](TransferEncodingObstructions.lean) · [Formules et portée](../../docs/complexity.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `0a1db451b5663e674141bb5fc3014af1c1af13d8cffae7bf3ccabef18825d23e`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `TransferEncodingObstructions.edge_tagging_breaks_cancellation`
- `TransferEncodingObstructions.mixed_length_expression_not_identically_zero`
- `TransferEncodingObstructions.mixed_lengths_cancel_at_one`
- `TransferEncodingObstructions.mixed_lengths_nonzero_at_two`
- `TransferEncodingObstructions.scalar_path_cancellation`

## Portée enregistrée

Exact finite algebraic identities and obstructions to restricted polynomial identity testing schemes. No proof of P≠NP, VP≠VNP or general circuit lower bounds.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.ZMod.Basic

/-!
Exact F₃ certificates for two failed scalar-transfer encodings. The functions
below are the evaluations of the corresponding formal expressions; a single
nonzero evaluation certifies that an expression is not the zero polynomial.
This file proves no complexity lower bound.
-/

namespace TransferEncodingObstructions

abbrev F3 := ZMod 3

theorem scalar_path_cancellation : (1 : F3) + 2 = 0 := by
  decide

def taggedEvaluation (x y : F3) : F3 := x + 2 * y

theorem edge_tagging_breaks_cancellation : taggedEvaluation 1 0 = 1 := by
  norm_num [taggedEvaluation]

def mixedLengthEvaluation (x : F3) : F3 := x + 2 * x ^ 2

theorem mixed_lengths_cancel_at_one : mixedLengthEvaluation 1 = 0 := by
  decide

theorem mixed_lengths_nonzero_at_two : mixedLengthEvaluation 2 = 1 := by
  decide

theorem mixed_length_expression_not_identically_zero :
    ∃ x : F3, mixedLengthEvaluation x ≠ 0 := by
  exact ⟨2, by decide⟩

#print axioms scalar_path_cancellation
#print axioms edge_tagging_breaks_cancellation
#print axioms mixed_lengths_cancel_at_one
#print axioms mixed_lengths_nonzero_at_two
#print axioms mixed_length_expression_not_identically_zero

end TransferEncodingObstructions
````
