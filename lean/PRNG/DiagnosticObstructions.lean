import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Exact counterexamples and identities from the TACM 2.0 audit (T5/T6/T14/T18).
These are negative results about interpretations of diagnostics, not attacks
on a particular deployment or cryptographic protocol.
-/

namespace PRNG.DiagnosticObstructions

theorem bridge_gap_zero (visited q : ℝ) (hq : q ≠ 0) :
    |visited / q - (1 - (q - visited) / q)| = 0 := by
  have h : visited / q - (1 - (q - visited) / q) = 0 := by
    field_simp
  rw [h, abs_zero]

theorem product_score_does_not_imply_componentwise_improvement :
    (2 : ℚ) * 2 * (2/5) > 1 ∧ (2/5 : ℚ) < 1 := by
  norm_num

theorem high_bits_not_additive :
    ((1 + 1) / 2 : ℕ) ≠ 1 / 2 + 1 / 2 := by decide

noncomputable def historicalMax (deviation : ℕ → ℝ) : ℕ → ℝ
  | 0 => |deviation 0|
  | n+1 => max (historicalMax deviation n) |deviation (n+1)|

theorem historicalMax_step (d : ℕ → ℝ) (n : ℕ) :
    historicalMax d n ≤ historicalMax d (n+1) := le_max_left _ _

theorem historicalMax_initial (d : ℕ → ℝ) (n : ℕ) :
    |d 0| ≤ historicalMax d n := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (historicalMax_step d n)

theorem historicalMax_monotone (d : ℕ → ℝ) : Monotone (historicalMax d) := by
  exact monotone_nat_of_le_succ (historicalMax_step d)

theorem historicalMax_cannot_decay (d : ℕ → ℝ) (h : d 0 ≠ 0) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, historicalMax d n < ε) := by
  intro hlim
  have hp : 0 < |d 0| := abs_pos.mpr h
  obtain ⟨N, hN⟩ := hlim (|d 0|/2) (by linarith)
  have hupper := hN N (le_refl N)
  have hlower := historicalMax_initial d N
  linarith

/-- A deterministic four-periodic stream has all four binary pairs equally often. -/
def cycleBit (n : ℕ) : ℕ := (n % 4) / 2

def cyclePairCount (a b : Fin 2) : ℕ :=
  (Finset.univ.filter fun phase : Fin 4 =>
    cycleBit phase.val = a.val ∧ cycleBit (phase.val+1) = b.val).card

def cycleZeroCount : ℕ :=
  (Finset.univ.filter fun phase : Fin 4 => cycleBit phase.val = 0).card

def cycleTripleZeroCount : ℕ :=
  (Finset.univ.filter fun phase : Fin 4 =>
    cycleBit phase.val = 0 ∧ cycleBit (phase.val+1) = 0 ∧ cycleBit (phase.val+2) = 0).card

theorem cycle_period_four (n : ℕ) : cycleBit (n+4) = cycleBit n := by
  simp [cycleBit, Nat.add_mod]

theorem cycle_pairs_uniform : ∀ a b : Fin 2, cyclePairCount a b = 1 := by decide

theorem cycle_zero_count : cycleZeroCount = 2 := by decide

theorem cycle_triple_zero_count : cycleTripleZeroCount = 0 := by decide

/-- Under a uniform initial phase, the three-time law fails the product identity. -/
theorem cycle_not_three_way_independent :
    (cycleTripleZeroCount : ℚ) / 4 ≠ ((cycleZeroCount : ℚ) / 4)^3 := by
  rw [cycle_triple_zero_count, cycle_zero_count]
  norm_num

end PRNG.DiagnosticObstructions
