# Complexity/QuadraticTreeGranularity — source et preuves en Markdown

[Source Lean](QuadraticTreeGranularity.lean) · [Formules et portée](../../docs/complexity.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `25c941537cfacd183df9f019530dbcf47c16445d534483c80eb88f582e1b343e`.
- Déclarations de ce fichier dans le catalogue : **7**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `QuadraticTreeGranularity.coefficient_lower_bound`
- `QuadraticTreeGranularity.gran_div_pow`
- `QuadraticTreeGranularity.gran_int_mul`
- `QuadraticTreeGranularity.gran_normalized_weighted_sum`
- `QuadraticTreeGranularity.gran_sum`
- `QuadraticTreeGranularity.gran_tree_sum`
- `QuadraticTreeGranularity.gran_weaken`

## Portée enregistrée

Exact finite algebraic identities and obstructions to restricted polynomial identity testing schemes. No proof of P≠NP, VP≠VNP or general circuit lower bounds.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite-denominator bookkeeping for the quadratic-query tree argument.

The file formalizes the arithmetic assembly only.  It does not formalize the
quadratic Gauss-sum/Walsh-spectrum theorem, nor the cited exact formula for
the granularity of Majority.  Those remain explicit external mathematical
inputs in the accompanying research note; neither is added to the formal
context as an assumption.
-/

namespace QuadraticTreeGranularity

/-- `Gran k x`: `x` is an integer multiple of `2⁻ᵏ`. -/
def Gran (k : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, x * (2 : ℚ) ^ k = z

/-- A coefficient needs at least `g` dyadic denominator bits. -/
def NeedsGran (g : ℕ) (x : ℚ) : Prop := ∀ k < g, ¬ Gran k x

theorem coefficient_lower_bound {h d g : ℕ} {x : ℚ}
    (hmin : NeedsGran g x) (htree : Gran (h + d) x) :
    g ≤ h + d := by
  by_contra hnot
  have hlt : h + d < g := Nat.lt_of_not_ge hnot
  exact hmin (h + d) hlt htree

theorem gran_weaken {k m : ℕ} {x : ℚ} (hkm : k ≤ m) (hx : Gran k x) :
    Gran m x := by
  rcases hx with ⟨z, hz⟩
  refine ⟨z * (2 : ℤ) ^ (m - k), ?_⟩
  calc
    x * (2 : ℚ) ^ m = (x * (2 : ℚ) ^ k) * (2 : ℚ) ^ (m - k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkm]
      rw [pow_add]
      ring
    _ = (z : ℚ) * (2 : ℚ) ^ (m - k) := by rw [hz]
    _ = ((z * (2 : ℤ) ^ (m - k) : ℤ) : ℚ) := by norm_cast

theorem gran_int_mul {k : ℕ} {x : ℚ} (c : ℤ) (hx : Gran k x) :
    Gran k ((c : ℚ) * x) := by
  rcases hx with ⟨z, hz⟩
  refine ⟨c * z, ?_⟩
  calc
    (c : ℚ) * x * (2 : ℚ) ^ k = (c : ℚ) * (x * (2 : ℚ) ^ k) := by ring
    _ = (c : ℚ) * (z : ℚ) := by rw [hz]
    _ = ((c * z : ℤ) : ℚ) := by norm_cast

theorem gran_sum {α : Type} [DecidableEq α] {k : ℕ} {s : Finset α}
    {f : α → ℚ} (hf : ∀ i ∈ s, Gran k (f i)) :
    Gran k (∑ i ∈ s, f i) := by
  classical
  let z : α → ℤ := fun i => if hi : i ∈ s then Classical.choose (hf i hi) else 0
  have hz (i : α) (hi : i ∈ s) : f i * (2 : ℚ) ^ k = (z i : ℚ) := by
    dsimp [z]
    rw [dif_pos hi]
    exact Classical.choose_spec (hf i hi)
  refine ⟨∑ i ∈ s, z i, ?_⟩
  calc
    (∑ i ∈ s, f i) * (2 : ℚ) ^ k = ∑ i ∈ s, f i * (2 : ℚ) ^ k := by
      rw [Finset.sum_mul]
    _ = ∑ i ∈ s, (z i : ℚ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hz i hi
    _ = ((∑ i ∈ s, z i : ℤ) : ℚ) := by norm_cast

theorem gran_div_pow {k t : ℕ} {x : ℚ} (hx : Gran k x) :
    Gran (k + t) (x / (2 : ℚ) ^ t) := by
  rcases hx with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  calc
    (x / (2 : ℚ) ^ t) * (2 : ℚ) ^ (k + t) = x * (2 : ℚ) ^ k := by
      rw [pow_add]
      have hne : (2 : ℚ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
      field_simp [hne]
      ring
    _ = z := hz

/-- A normalized signed sum of coefficients gains only the expected `t`
    denominator bits. Integer weights include the Walsh signs `±1`. -/
theorem gran_normalized_weighted_sum {α : Type} [DecidableEq α]
    {k t : ℕ} {s : Finset α} {f : α → ℚ} {w : α → ℤ}
    (hf : ∀ i ∈ s, Gran k (f i)) :
    Gran (k + t) ((∑ i ∈ s, (w i : ℚ) * f i) / (2 : ℚ) ^ t) := by
  apply gran_div_pow
  apply gran_sum
  intro i hi
  exact gran_int_mul (w i) (hf i hi)

/-- Leaves may stop at different depths.  If each leaf coefficient has the
    path-length denominator increment, their signed sum is in the common
    denominator determined by the maximum depth. -/
theorem gran_tree_sum {α : Type} [DecidableEq α]
    {h d : ℕ} {leaves : Finset α} {depth : α → ℕ} {coeff : α → ℚ}
    (hdepth : ∀ leaf ∈ leaves, depth leaf ≤ d)
    (hleaf : ∀ leaf ∈ leaves, Gran (h + depth leaf) (coeff leaf)) :
    Gran (h + d) (∑ leaf ∈ leaves, coeff leaf) := by
  apply gran_sum
  intro leaf hleafMem
  exact gran_weaken (Nat.add_le_add_left (hdepth leaf hleafMem) h)
    (hleaf leaf hleafMem)

end QuadraticTreeGranularity

#print axioms QuadraticTreeGranularity.gran_weaken
#print axioms QuadraticTreeGranularity.coefficient_lower_bound
#print axioms QuadraticTreeGranularity.gran_int_mul
#print axioms QuadraticTreeGranularity.gran_sum
#print axioms QuadraticTreeGranularity.gran_div_pow
#print axioms QuadraticTreeGranularity.gran_normalized_weighted_sum
#print axioms QuadraticTreeGranularity.gran_tree_sum
````
