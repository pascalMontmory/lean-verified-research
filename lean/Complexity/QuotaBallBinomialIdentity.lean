import Mathlib.Data.Nat.Choose.Sum

open Finset BigOperators

namespace QuotaBallBinomialIdentity

def V (s r : ℕ) : ℕ := ∑ i ∈ Finset.range (r + 1), Nat.choose s i

theorem V_zero (s : ℕ) : V s 0 = 1 := by
  simp [V]

theorem V_succ (s r : ℕ) : V s (r + 1) = V s r + Nat.choose s (r + 1) := by
  unfold V
  rw [Finset.sum_range_succ]

theorem V_next_row (s r : ℕ) :
    V (s + 1) (r + 1) = V s (r + 1) + V s r := by
  induction r with
  | zero =>
      simp [V, Finset.sum_range_succ, Nat.choose_one_right]
      ring
  | succ r ih =>
      calc
        V (s + 1) (r + 2) = V (s + 1) (r + 1) + Nat.choose (s + 1) (r + 2) :=
          V_succ (s + 1) (r + 1)
        _ = (V s (r + 1) + V s r) + Nat.choose (s + 1) (r + 2) := by rw [ih]
        _ = V s (r + 2) + V s (r + 1) := by
          rw [V_succ s (r + 1), V_succ s r, Nat.choose_succ_succ']
          ring

theorem weightedVolume (s R : ℕ) :
    (∑ m ∈ Finset.range (R + 1), Nat.choose (s + 1) (m + 1) * V s m) =
      V s R * V s (R + 1) := by
  induction R with
  | zero =>
      simp [V, Finset.sum_range_succ]
      ring
  | succ R ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ']
      have h1 := V_succ s R
      have h2 : V s (R + 2) = V s (R + 1) + Nat.choose s (R + 2) := by
        simpa [Nat.add_assoc] using V_succ s (R + 1)
      rw [h2, h1]
      ring

theorem weightedSquare (s R : ℕ) :
    (∑ j ∈ Finset.range (R + 1), Nat.choose s j * V (s + 1) j) =
      V s R * V s R := by
  induction R with
  | zero =>
      simp [V]
  | succ R ih =>
      have hrow := V_next_row s R
      have hv := V_succ s R
      rw [Finset.sum_range_succ, ih, hrow, hv]
      ring

#print axioms V_zero
#print axioms V_succ
#print axioms V_next_row
#print axioms weightedVolume
#print axioms weightedSquare

end QuotaBallBinomialIdentity
