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
