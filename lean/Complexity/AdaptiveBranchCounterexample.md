# Complexity/AdaptiveBranchCounterexample — source et preuves en Markdown

[Source Lean](AdaptiveBranchCounterexample.lean) · [Formules et portée](../../docs/complexity.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `bc9814e1b68e9dc800bdd342b14c40cb6506bf6ae495d464ea27ae0558455d37`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `AdaptiveBranchCounterexample.adaptive_transcripts_differ_on_pair`
- `AdaptiveBranchCounterexample.frozen_branch_agreement_does_not_imply_adaptive_agreement`
- `AdaptiveBranchCounterexample.frozen_branch_map_agrees_on_pair`

## Portée enregistrée

Exact finite algebraic identities and obstructions to restricted polynomial identity testing schemes. No proof of P≠NP, VP≠VNP or general circuit lower bounds.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
/-!
Finite obstruction to a naive fixed-branch use of a local-map sumset lemma.

This is not a counterexample to the published lemma or a lower bound. It shows
that equality for the list of queries on a branch which the inputs do not take
does not imply equality of their adaptive transcripts.
-/

namespace AdaptiveBranchCounterexample

def xorBit (x y : Bool) : Bool := if x then !y else y

def xorInput (x y : Bool × Bool) : Bool × Bool :=
  (xorBit x.1 y.1, xorBit x.2 y.2)

-- First query reads the first input bit. On the second level, both possible
-- queries use the same one-bit support {second input bit}; the selected query
-- depends on the first answer.
def frozenBranchZero (x : Bool × Bool) : Bool × Bool :=
  (x.1, false)

def adaptiveTranscript (x : Bool × Bool) : Bool × Bool :=
  (x.1, if x.1 then x.2 else false)

def a : Bool × Bool := (true, false)
def b : Bool × Bool := (false, true)

theorem frozen_branch_map_agrees_on_pair :
    frozenBranchZero a = frozenBranchZero (xorInput a b) := by
  decide

theorem adaptive_transcripts_differ_on_pair :
    adaptiveTranscript a ≠ adaptiveTranscript (xorInput a b) := by
  decide

theorem frozen_branch_agreement_does_not_imply_adaptive_agreement :
    ∃ x y : Bool × Bool,
      frozenBranchZero x = frozenBranchZero (xorInput x y) ∧
      adaptiveTranscript x ≠ adaptiveTranscript (xorInput x y) := by
  exact ⟨a, b, frozen_branch_map_agrees_on_pair,
    adaptive_transcripts_differ_on_pair⟩

#print axioms frozen_branch_map_agrees_on_pair
#print axioms adaptive_transcripts_differ_on_pair
#print axioms frozen_branch_agreement_does_not_imply_adaptive_agreement

end AdaptiveBranchCounterexample
````
