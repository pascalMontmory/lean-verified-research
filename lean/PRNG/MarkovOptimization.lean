import PRNG.LawOperations
import Mathlib.Data.Nat.Prime

/-! Exact formulas behind transition-count vectorization and shared diagnostics.
NumPy floating-point behavior and measured runtime are outside these theorems. -/
open scoped BigOperators
namespace PRNG.MarkovOptimization

def pairCode (q destination source : ℕ) := q*destination+source

theorem pair_code_injective (q d d' s s' : ℕ) (hq : 0 < q)
    (hs : s < q) (hs' : s' < q) (h : pairCode q d s = pairCode q d' s') :
    d = d' ∧ s = s' := by
  have he := congrArg (fun x => x%q) h
  simp [pairCode, Nat.add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at he
  subst s'
  have hm : q*d = q*d' := by unfold pairCode at h; omega
  exact ⟨Nat.eq_of_mul_eq_mul_left hq hm, rfl⟩

theorem encoded_count_eq {ι : Type*} [Fintype ι] (q d s : ℕ) (hq : 0 < q)
    (destination source : ι → ℕ) (hs : s < q) (hsource : ∀ i, source i < q) :
    (Finset.univ.filter fun i => pairCode q (destination i) (source i) = pairCode q d s).card =
      (Finset.univ.filter fun i => destination i = d ∧ source i = s).card := by
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact pair_code_injective q _ _ _ _ hq (hsource i) hs h
  · rintro ⟨hd, hs⟩
    rw [hd, hs]

theorem uniform_propagation_row_sum {q : ℕ} (P : Fin q → Fin q → ℝ) (i : Fin q) :
    (∑ j, P i j*(1/(q:ℝ))) = (∑ j, P i j)/(q:ℝ) := by
  rw [← Finset.sum_mul]
  ring

/-- Appending negatives and truncating to the original length adds no antithetic samples. -/
theorem full_length_antithetic_noop (x : List ℝ) :
    (x ++ x.map (fun z => -z)).take x.length = x := by simp

end PRNG.MarkovOptimization
