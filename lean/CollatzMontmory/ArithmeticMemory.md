# CollatzMontmory/ArithmeticMemory — source et preuves en Markdown

[Source Lean](ArithmeticMemory.lean) · [Formules et portée](../../docs/collatz-montmory.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `0bc794191a1175e999bea8a64fc95435fc41b930dc33cf139fad138452808b41`.
- Déclarations de ce fichier dans le catalogue : **8**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `CollatzMontmory.descent_iff_affine`
- `CollatzMontmory.descent_requires_crossing`
- `CollatzMontmory.halfStep_affine`
- `CollatzMontmory.no_descent_before_crossing`
- `CollatzMontmory.non_descent_start_bound`
- `CollatzMontmory.parityCount_le`
- `CollatzMontmory.trajectory_affine`
- `CollatzMontmory.trajectory_congruence`

## Portée enregistrée

Exact affine memory identity 2^k\*T^k(n)=3^s\*n+Q, with s and Q computed along the actual half-step orbit. Congruence, necessary coefficient crossing for descent, and the bound n\<=Q/(2^k-3^s) on a non-descending trajectory when the denominator is positive. No logarithmic enclosure or external computational theorem is imported.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import CollatzMontmory.OddDynamics

/-! The affine memory identity is tied to actual half-step Collatz trajectories.
It supplies necessary conditions and finite stopping bounds, not convergence. -/
namespace CollatzMontmory
open TwinTransfer

def parityCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => parityCount n k + (collatzStep^[k]) n % 2

def memoryOffset (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 3^((collatzStep^[k]) n%2)*memoryOffset n k +
      ((collatzStep^[k]) n%2)*2^k

theorem parityCount_le (n k : ℕ) : parityCount n k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [parityCount]
    omega

theorem halfStep_affine (n : ℕ) :
    2*collatzStep n = 3^(n%2)*n+n%2 := by
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h with h | h <;> simp [collatzStep,h] <;> omega

theorem trajectory_affine (n k : ℕ) :
    2^k*(collatzStep^[k]) n = 3^(parityCount n k)*n+memoryOffset n k := by
  induction k with
  | zero => simp [parityCount,memoryOffset]
  | succ k ih =>
    rw [pow_succ,Function.iterate_succ_apply']
    calc
      _ = 2^k*(2*collatzStep ((collatzStep^[k]) n)) := by ring
      _ = 2^k*(3^((collatzStep^[k]) n%2)*(collatzStep^[k]) n+
          (collatzStep^[k]) n%2) := by rw [halfStep_affine]
      _ = 3^((collatzStep^[k]) n%2)*(2^k*(collatzStep^[k]) n)+
          ((collatzStep^[k]) n%2)*2^k := by ring
      _ = 3^((collatzStep^[k]) n%2)*(3^(parityCount n k)*n+memoryOffset n k)+
          ((collatzStep^[k]) n%2)*2^k := by rw [ih]
      _ = _ := by simp only [parityCount,memoryOffset,pow_add]; ring

theorem trajectory_congruence (n k : ℕ) :
    (3^(parityCount n k)*n+memoryOffset n k) % 2^k = 0 := by
  rw [← trajectory_affine]
  simp

theorem descent_iff_affine (n k : ℕ) :
    (collatzStep^[k]) n < n ↔
      3^(parityCount n k)*n+memoryOffset n k < 2^k*n := by
  rw [← trajectory_affine]
  exact (mul_lt_mul_left (show 0 < (2:ℕ)^k by positivity)).symm

theorem no_descent_before_crossing (n k : ℕ)
    (hc : 2^k ≤ 3^(parityCount n k)) : n ≤ (collatzStep^[k]) n := by
  by_contra h
  have hlt : (collatzStep^[k]) n < n := by omega
  have hmem := (descent_iff_affine n k).mp hlt
  have hp := Nat.mul_le_mul_right n hc
  omega

theorem descent_requires_crossing (n k : ℕ) (h : (collatzStep^[k]) n < n) :
    3^(parityCount n k) < 2^k := by
  by_contra hc
  have := no_descent_before_crossing n k (by omega)
  omega

theorem non_descent_start_bound (n k : ℕ)
    (hc : 3^(parityCount n k) < 2^k) (hn : n ≤ (collatzStep^[k]) n) :
    n ≤ memoryOffset n k / (2^k-3^(parityCount n k)) := by
  have hp := Nat.mul_le_mul_left (2^k) hn
  rw [trajectory_affine] at hp
  have he : (2^k-3^(parityCount n k))*n+3^(parityCount n k)*n = 2^k*n := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt hc)]
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hc)).mpr
  rw [Nat.mul_comm]
  omega

end CollatzMontmory
````
