import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Tactic.FinCases

noncomputable section

set_option maxHeartbeats 1000000

namespace DirectionObstruction

open MvPolynomial

variable {R : Type*} [CommRing R]

def witness : MvPolynomial (Fin 6) R :=
  let x : Fin 6 → MvPolynomial (Fin 6) R := X
  (x 0 - x 1) * (x 2 - x 3) * (x 4 - x 5)

theorem witness_at_one :
    eval (fun i : Fin 6 => if i = 0 ∨ i = 2 ∨ i = 4 then 1 else 0)
      (witness : MvPolynomial (Fin 6) R) = 1 := by
  simp [witness]

#print axioms witness_at_one

theorem witness_nonzero [Nontrivial R] :
    (witness : MvPolynomial (Fin 6) R) ≠ 0 := by
  intro h
  have he := witness_at_one (R := R)
  rw [h, map_zero] at he
  exact zero_ne_one he

theorem witness_on_axis (j : Fin 6) (a : R) :
    eval (Pi.single j a) (witness : MvPolynomial (Fin 6) R) = 0 := by
  fin_cases j <;> simp [witness, Pi.single_apply]

theorem gradient_on_axis (i j : Fin 6) (a : R) :
    eval (Pi.single j a) (pderiv i (witness : MvPolynomial (Fin 6) R)) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [witness, pderiv_mul, map_sub, Pi.single_apply]

theorem hessian_times_ones_zero (i : Fin 6) :
    (∑ j : Fin 6, pderiv j (pderiv i (witness : MvPolynomial (Fin 6) R))) = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change pderiv 0 (pderiv i witness) +
    (pderiv 1 (pderiv i witness) +
    (pderiv 2 (pderiv i witness) +
    (pderiv 3 (pderiv i witness) +
    (pderiv 4 (pderiv i witness) + pderiv 5 (pderiv i witness))))) = (0 : MvPolynomial (Fin 6) R)
  fin_cases i <;>
    simp [witness, pderiv_mul, map_sub, map_add, pderiv_C, Pi.single_apply]

theorem mixed_second_derivative_detects :
    eval (Pi.single (4 : Fin 6) (1 : R))
      (pderiv 0 (pderiv 2 (witness : MvPolynomial (Fin 6) R))) = 1 := by
  simp [witness, pderiv_mul, map_sub, map_add, pderiv_C, Pi.single_apply]

theorem witness_degree_le_three [Nontrivial R] :
    (witness : MvPolynomial (Fin 6) R).totalDegree ≤ 3 := by
  let x : Fin 6 → MvPolynomial (Fin 6) R := X
  have h (i j : Fin 6) : (x i - x j).totalDegree ≤ 1 := by
    simpa [x] using totalDegree_sub (x i) (x j)
  change ((x 0 - x 1) * (x 2 - x 3) * (x 4 - x 5)).totalDegree ≤ 3
  calc
    _ ≤ ((x 0 - x 1) * (x 2 - x 3)).totalDegree +
        (x 4 - x 5).totalDegree := totalDegree_mul _ _
    _ ≤ ((x 0 - x 1).totalDegree + (x 2 - x 3).totalDegree) +
        (x 4 - x 5).totalDegree := Nat.add_le_add_right (totalDegree_mul _ _) _
    _ ≤ (1 + 1) + 1 := Nat.add_le_add (Nat.add_le_add (h 0 1) (h 2 3)) (h 4 5)
    _ = 3 := rfl

theorem compressed_test_not_complete [Nontrivial R] :
    ∃ f : MvPolynomial (Fin 6) R,
      f ≠ 0 ∧ f.totalDegree ≤ 3 ∧
      (∀ j a, eval (Pi.single j a) f = 0) ∧
      (∀ i j a, eval (Pi.single j a) (pderiv i f) = 0) ∧
      (∀ i, (∑ j : Fin 6, pderiv j (pderiv i f)) = 0) := by
  exact ⟨witness, witness_nonzero, witness_degree_le_three,
    witness_on_axis, gradient_on_axis, hessian_times_ones_zero⟩

#print axioms witness_nonzero
#print axioms witness_on_axis
#print axioms gradient_on_axis
#print axioms hessian_times_ones_zero
#print axioms mixed_second_derivative_detects
#print axioms witness_degree_le_three
#print axioms compressed_test_not_complete

theorem annihilating_coefficients {K : Type*} [Field K] (m : ℕ)
    (v : Fin m → Fin (m + 1) → K) :
    ∃ a : Fin (m + 1) → K, a ≠ 0 ∧ ∀ j, ∑ i, v j i * a i = 0 := by
  let L : (Fin (m + 1) → K) →ₗ[K] (Fin m → K) :=
    { toFun := fun a j => ∑ i, v j i * a i
      map_add' := by
        intro a b
        ext j
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        ext j
        simp [Finset.mul_sum, mul_left_comm] }
  have hk : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨a, ha, hne⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨a, hne, ?_⟩
  intro j
  exact congrFun (LinearMap.mem_ker.mp ha) j

#print axioms annihilating_coefficients

end DirectionObstruction
