# CollatzMontmory/BoundChange — source et preuves en Markdown

[Source Lean](BoundChange.lean) · [Formules et portée](../../docs/collatz-montmory.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `9687a9960cef2c47321a21fc931dc4d4bc9f55f1824e7f6671822e69c5c0d0db`.
- Déclarations de ce fichier dans le catalogue : **15**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `CollatzMontmory.firstHit_at_zero`
- `CollatzMontmory.firstHit_bound_order`
- `CollatzMontmory.firstHit_concat`
- `CollatzMontmory.firstHit_correction_bound`
- `CollatzMontmory.firstHit_decomposition`
- `CollatzMontmory.firstHit_entrance_bounds`
- `CollatzMontmory.firstHit_of_reachable`
- `CollatzMontmory.firstHit_suffix`
- `CollatzMontmory.firstHit_unique`
- `CollatzMontmory.orbit_add`
- `CollatzMontmory.pair_score_bounds`
- `CollatzMontmory.score_correction`
- `CollatzMontmory.score_remainder`
- `CollatzMontmory.score_remainder_bounds`
- `CollatzMontmory.score_scaling`

## Portée enregistrée

Uniqueness, existence from a reachability witness, monotonicity, concatenation and suffix identities for first entrances below nested bounds. Exact score corrections, a nonnegative remainder bounded by L\*d^2/t^3 under L\>=0,t\>0,d\>=0, and pair-score min/max bounds. No assumption that every orbit reaches a bound.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import CollatzMontmory.OddDynamics

/-! First entrance and exact score corrections. All first-hit claims carry
explicit finite witnesses; no stopping time is postulated for every start. -/
namespace CollatzMontmory
open TwinTransfer

theorem orbit_add (n k l : ℕ) :
    (collatzStep^[k+l]) n = (collatzStep^[l]) ((collatzStep^[k]) n) := by
  rw [Nat.add_comm,Function.iterate_add_apply]

theorem firstHit_unique {B n k l : ℕ} (hk : firstHit B n k)
    (hl : firstHit B n l) : k = l := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact (not_lt_of_ge hk.1) (hl.2 k h)
  · exact (not_lt_of_ge hl.1) (hk.2 l h)

theorem firstHit_at_zero {B n : ℕ} (h : n ≤ B) : firstHit B n 0 := by
  exact ⟨h,by intro j hj; omega⟩

theorem firstHit_of_reachable {B n k : ℕ} (h : (collatzStep^[k]) n ≤ B) :
    ∃ t ≤ k, firstHit B n t := by
  have hex : ∃ t, (collatzStep^[t]) n ≤ B := ⟨k,h⟩
  refine ⟨Nat.find hex,Nat.find_min' hex h,Nat.find_spec hex,?_⟩
  intro j hj
  exact Nat.lt_of_not_ge (Nat.find_min hex hj)

theorem firstHit_entrance_bounds {B n k : ℕ} (hn : 0 < n)
    (hk : firstHit B n k) : 1 ≤ (collatzStep^[k]) n ∧ (collatzStep^[k]) n ≤ B :=
  ⟨halfStep_orbit_positive n k hn,hk.1⟩

theorem firstHit_bound_order {B₁ B₂ n k l : ℕ} (hB : B₁ ≤ B₂)
    (hk : firstHit B₁ n k) (hl : firstHit B₂ n l) : l ≤ k := by
  by_contra h
  have := hl.2 k (by omega)
  have := hk.1
  omega

theorem firstHit_concat {B₁ B₂ n k l : ℕ} (hB : B₁ ≤ B₂)
    (hk : firstHit B₂ n k) (hl : firstHit B₁ ((collatzStep^[k]) n) l) :
    firstHit B₁ n (k+l) := by
  refine ⟨?_,?_⟩
  · rw [orbit_add]
    exact hl.1
  · intro j hj
    by_cases hjk : j < k
    · exact lt_of_le_of_lt hB (hk.2 j hjk)
    · have hsmall : j-k < l := by omega
      have h := hl.2 (j-k) hsmall
      have he : k+(j-k) = j := by omega
      rw [← orbit_add,he] at h
      exact h

theorem firstHit_decomposition {B₁ B₂ n k l t : ℕ} (hB : B₁ ≤ B₂)
    (hk : firstHit B₂ n k) (hl : firstHit B₁ ((collatzStep^[k]) n) l)
    (ht : firstHit B₁ n t) : t = k+l :=
  firstHit_unique ht (firstHit_concat hB hk hl)

theorem firstHit_suffix {B₁ B₂ n k t : ℕ} (hB : B₁ ≤ B₂)
    (hk : firstHit B₂ n k) (ht : firstHit B₁ n t) :
    firstHit B₁ ((collatzStep^[k]) n) (t-k) := by
  have hkt := firstHit_bound_order hB ht hk
  constructor
  · rw [← orbit_add,Nat.add_sub_of_le hkt]
    exact ht.1
  · intro j hj
    rw [← orbit_add]
    exact ht.2 (k+j) (by omega)

theorem firstHit_correction_bound {B₁ B₂ n k l t D : ℕ} (hB : B₁ ≤ B₂)
    (hk : firstHit B₂ n k) (hl : firstHit B₁ ((collatzStep^[k]) n) l)
    (ht : firstHit B₁ n t) (hD : l ≤ D) : t ≤ k+D := by
  rw [firstHit_decomposition hB hk hl ht]
  omega

theorem score_correction (L t d : ℝ) (ht : t ≠ 0) (hd : t+d ≠ 0) :
    L/(t+d)-L/t = -L*d/(t*(t+d)) := by
  field_simp
  ring

theorem score_scaling (L t d : ℝ) (ht : t ≠ 0) :
    L/(t+d) = (L/t)*(t/(t+d)) := by
  field_simp

theorem score_remainder (L t d : ℝ) (ht : t ≠ 0) (hd : t+d ≠ 0) :
    L/(t+d)-L/t+L*d/t^2 = L*d^2/(t^2*(t+d)) := by
  field_simp
  ring

theorem score_remainder_bounds (L t d : ℝ) (hL : 0 ≤ L) (ht : 0 < t)
    (hd : 0 ≤ d) :
    0 ≤ L/(t+d)-L/t+L*d/t^2 ∧
    L/(t+d)-L/t+L*d/t^2 ≤ L*d^2/t^3 := by
  rw [score_remainder L t d (ne_of_gt ht) (by linarith)]
  constructor
  · positivity
  · have he : t^2*t ≤ t^2*(t+d) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h := div_le_div_of_nonneg_left (mul_nonneg hL (sq_nonneg d))
      (by positivity : 0 < t^2*t) he
    simpa only [show t^2*t = t^3 by ring] using h

theorem pair_score_bounds (a b r s : ℝ) :
    min a b - max r s ≤ min (a-r) (b-s) ∧
    min (a-r) (b-s) ≤ min a b - min r s := by
  constructor
  · exact le_min (by have := min_le_left a b; have := le_max_left r s; linarith)
      (by have := min_le_right a b; have := le_max_right r s; linarith)
  · rcases le_total a b with h | h
    · rw [min_eq_left h]
      have := min_le_left (a-r) (b-s)
      have := min_le_left r s
      linarith
    · rw [min_eq_right h]
      have := min_le_right (a-r) (b-s)
      have := min_le_right r s
      linarith

end CollatzMontmory
````
