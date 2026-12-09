import Mathlib.Data.Nat.Defs
import Lean.Elab.Tactic.Omega

/-!
Necessary arithmetic condition for a fiber profile paired by translation.
This file does not formalize Reed--Muller information sets, affine maps, or
the Hamming-threshold classification of the exceptional displacement.
-/

namespace AffineBallQuotaObstruction

/-- If a paired fiber profile has the prescribed two quota values, the pair
must consist of one low and one high fiber, and the high quota must be N/2. -/
theorem quota_pair_forces_midpoint_and_flip
    {α : Type} (N K : ℕ) (low : α → Bool) (shift : α → α)
    (hKpos : 0 < K) (hKlt : K < N)
    (hpair : ∀ x,
      (K + N * (if low x then 1 else 0)) +
        (K + N * (if low (shift x) then 1 else 0)) = 2 * N) :
    ∀ x, 2 * K = N ∧ low (shift x) = !low x := by
  intro x
  have hp := hpair x
  cases h₁ : low x <;> cases h₂ : low (shift x) <;>
    simp [h₁, h₂] at hp <;> simp [h₁, h₂] <;> omega

end AffineBallQuotaObstruction

#print axioms AffineBallQuotaObstruction.quota_pair_forces_midpoint_and_flip
