# Complexity/SparseZeroCutoff — source et preuves en Markdown

[Source Lean](SparseZeroCutoff.lean) · [Formules et portée](../../docs/complexity.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `62eac73c00491fbde21af984d09c30303d11c7e2993b6517b21114e5f70a5900`.
- Déclarations de ce fichier dans le catalogue : **2**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `SparseZeroCutoff.left_sketch_zero`
- `SparseZeroCutoff.rank_one_product`

## Portée enregistrée

Exact finite algebraic identities and obstructions to restricted polynomial identity testing schemes. No proof of P≠NP, VP≠VNP or general circuit lower bounds.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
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
````
