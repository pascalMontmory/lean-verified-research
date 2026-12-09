import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! TACM 2.0 T6. Exact operator for (a,b) -> (b,fair bit).
Two steps erase a centered observable, while one step need not contract it
to zero. Eigenvalues alone must not be substituted for an operator norm. -/
namespace PRNG.NonNormalChain

def State := Bool × Bool
noncomputable def transition (f : State → ℝ) (s : State) : ℝ :=
  (f (s.2, false) + f (s.2, true))/2
noncomputable def average (f : State → ℝ) : ℝ :=
  (f (false,false)+f (false,true)+f (true,false)+f (true,true))/4
def firstBit (s : State) : ℝ := if s.1 then -1 else 1

theorem two_steps_average (f : State → ℝ) (s : State) :
    transition (transition f) s = average f := by
  unfold transition average
  ring

theorem average_preserved (f : State → ℝ) : average (transition f) = average f := by
  unfold average transition
  ring

theorem centered_two_steps (f : State → ℝ) (hf : average f = 0) (s : State) :
    transition (transition f) s = 0 := by rw [two_steps_average, hf]

theorem firstBit_centered : average firstBit = 0 := by norm_num [average, firstBit]

theorem one_step_nonzero : transition firstBit (false,false) = 1 := by
  norm_num [transition, firstBit]

theorem zero_factor_bound_false : ¬ |transition firstBit (false,false)| ≤ 0 * (1:ℝ) := by
  rw [one_step_nonzero]
  norm_num

end PRNG.NonNormalChain
