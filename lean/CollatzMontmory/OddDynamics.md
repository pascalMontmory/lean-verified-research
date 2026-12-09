# CollatzMontmory/OddDynamics — source et preuves en Markdown

[Source Lean](OddDynamics.lean) · [Formules et portée](../../docs/collatz-montmory.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `678e7f7689337d2af52fa915ad7e4d7d368704250f5e4baf4a49e5055fc765fb`.
- Déclarations de ce fichier dans le catalogue : **12**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `CollatzMontmory.halfStep_orbit_positive`
- `CollatzMontmory.halfStep_positive`
- `CollatzMontmory.oddStep_descends`
- `CollatzMontmory.oddStep_not_dvd_three`
- `CollatzMontmory.oddStep_of_factor`
- `CollatzMontmory.oddStep_pos_odd`
- `CollatzMontmory.oddStep_power_factor`
- `CollatzMontmory.stripTwos_factor`
- `CollatzMontmory.stripTwos_le`
- `CollatzMontmory.stripTwos_odd`
- `CollatzMontmory.stripTwos_pos_odd`
- `CollatzMontmory.stripTwos_pow_mul`

## Portée enregistrée

Total removal of powers of two, positive odd outputs, exact factorization and odd-only Collatz map U(n); nondivisibility by three and a sufficient descent condition. Positive half-step T trajectories. No global convergence.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Transfer.CollatzCutoff

/-! Exact positive-integer dynamics, without a global convergence assumption.
The odd-only map removes every factor of two from 3*n+1. -/
namespace CollatzMontmory

def stripTwos (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else
  if n % 2 = 0 then stripTwos (n / 2) else n
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem stripTwos_pos_odd (n : ℕ) (hn : 0 < n) :
    0 < stripTwos n ∧ stripTwos n % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [stripTwos]
    split_ifs with hz he
    · omega
    · exact ih (n/2) (Nat.div_lt_self hn (by decide)) (by omega)
    · exact ⟨hn, by omega⟩

theorem stripTwos_le (n : ℕ) : stripTwos n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [stripTwos]
    split_ifs with hz he
    · omega
    · exact le_trans (ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))) (Nat.div_le_self _ _)
    · exact le_rfl

theorem stripTwos_odd {m : ℕ} (hm : m % 2 = 1) : stripTwos m = m := by
  rw [stripTwos]
  split_ifs <;> omega

theorem stripTwos_pow_mul (a m : ℕ) (hm : m % 2 = 1) :
    stripTwos (2^a*m) = m := by
  induction a with
  | zero => simpa using stripTwos_odd hm
  | succ a ih =>
    have hp : 0 < 2^a*m := Nat.mul_pos (pow_pos (by decide) _) (by omega)
    rw [pow_succ]
    rw [show 2^a*2*m = 2*(2^a*m) by ring,stripTwos]
    simp [Nat.ne_of_gt (by omega : 0 < 2*(2^a*m)),ih]

theorem stripTwos_factor (n : ℕ) : ∃ a : ℕ, n = 2^a*stripTwos n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n; exact ⟨0, by simp [stripTwos]⟩
    by_cases he : n%2 = 0
    · obtain ⟨a,ha⟩ := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))
      refine ⟨a+1,?_⟩
      rw [stripTwos,dif_neg hz,if_pos he,pow_succ]
      calc
        n = 2*(n/2) := by omega
        _ = 2*(2^a*stripTwos (n/2)) := congrArg (fun x : ℕ => 2*x) ha
        _ = _ := by ring
    · exact ⟨0, by simp [stripTwos,hz,he]⟩

def oddStep (n : ℕ) : ℕ := stripTwos (3*n+1)

theorem oddStep_pos_odd (n : ℕ) : 0 < oddStep n ∧ oddStep n % 2 = 1 :=
  stripTwos_pos_odd _ (by omega)

theorem oddStep_power_factor (n : ℕ) (hn : n%2 = 1) :
    ∃ a : ℕ, 0 < a ∧ 2^a*oddStep n = 3*n+1 := by
  obtain ⟨a,ha⟩ := stripTwos_factor (3*n+1)
  refine ⟨a,?_,ha.symm⟩
  by_contra h
  have hz : a = 0 := by omega
  rw [hz,pow_zero,one_mul] at ha
  have ho := (oddStep_pos_odd n).2
  change stripTwos (3*n+1)%2 = 1 at ho
  rw [← ha] at ho
  omega

theorem oddStep_of_factor {n a m : ℕ} (hm : m%2 = 1)
    (h : 2^a*m = 3*n+1) : oddStep n = m := by
  unfold oddStep
  rw [← h]
  exact stripTwos_pow_mul a m hm

theorem oddStep_not_dvd_three (n : ℕ) : ¬ 3 ∣ oddStep n := by
  obtain ⟨a,ha⟩ := stripTwos_factor (3*n+1)
  intro h
  obtain ⟨k,hk⟩ := h
  change oddStep n = 3*k at hk
  change 3*n+1 = 2^a*oddStep n at ha
  rw [hk] at ha
  have hm := congrArg (fun x : ℕ => x%3) ha
  simp [Nat.add_mod,Nat.mul_mod] at hm

theorem oddStep_descends {n a : ℕ} (hn : 1 < n) (ha : 2 ≤ a)
    (h : 2^a*oddStep n = 3*n+1) : oddStep n < n := by
  have hp : 4 ≤ 2^a := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    norm_num at this ⊢
    exact this
  have hm := Nat.mul_le_mul_right (oddStep n) hp
  nlinarith

theorem halfStep_positive (n : ℕ) (hn : 0 < n) :
    0 < TwinTransfer.collatzStep n := by
  unfold TwinTransfer.collatzStep
  split_ifs <;> omega

theorem halfStep_orbit_positive (n k : ℕ) (hn : 0 < n) :
    0 < (TwinTransfer.collatzStep^[k]) n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact halfStep_positive _ ih

end CollatzMontmory
````
