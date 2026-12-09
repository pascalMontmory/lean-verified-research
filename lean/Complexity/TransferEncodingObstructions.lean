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
