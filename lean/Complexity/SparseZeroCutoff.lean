import Mathlib.Data.Matrix.Basic

/-!
Exact algebraic core of the sparse-recovery false-positive construction.
The file proves only the rank-one identities; existence of a dense common
kernel vector for the recovery sketches is established in the accompanying
mathematical note, not hidden in this Lean lemma.
-/

namespace SparseZeroCutoff

open Matrix

variable {K : Type*} [Field K]
variable {n : ℕ}

def firstColumn (u : Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j => if j = 0 then u i else 0

def firstRow (v : Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j => if i = 0 then v j else 0

theorem rank_one_product (u v : Fin (n + 1) → K) (i j : Fin (n + 1)) :
    (firstColumn u * firstRow v) i j = u i * v j := by
  classical
  simp [firstColumn, firstRow, Matrix.mul_apply]

theorem left_sketch_zero
    {m g : ℕ}
    (u v : Fin (n + 1) → K)
    (H : Matrix (Fin (m + 1)) (Fin (n + 1)) K)
    (G : Matrix (Fin (g + 1)) (Fin (n + 1)) K)
    (hu : ∀ a, ∑ i, H a i * u i = 0) :
    H * (firstColumn u * firstRow v) * Gᵀ = 0 := by
  classical
  have hprod : firstColumn u * firstRow v = fun i j => u i * v j := by
    ext i j
    exact rank_one_product u v i j
  have hleft : H * (firstColumn u * firstRow v) = 0 := by
    ext a j
    change (∑ i, H a i * (firstColumn u * firstRow v) i j) = 0
    rw [hprod]
    change (∑ i, H a i * (u i * v j)) = 0
    calc
      (∑ i, H a i * (u i * v j)) = ∑ i, (H a i * u i) * v j := by
        congr 1
        funext i
        ring
      _ = (∑ i, H a i * u i) * v j := by rw [← Finset.sum_mul]
      _ = 0 := by rw [hu a]; simp
  rw [hleft]
  simp

end SparseZeroCutoff

#print axioms SparseZeroCutoff.rank_one_product
#print axioms SparseZeroCutoff.left_sketch_zero
