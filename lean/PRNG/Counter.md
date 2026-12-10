# PRNG/Counter — source et preuves en Markdown

[Source Lean](Counter.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `197f21c60e7c6da3a4762437c4e89851ca40de9f5cae15a394a5efca5025493e`.
- Déclarations de ce fichier dans le catalogue : **8**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.Counter.evaluation_order`
- `PRNG.Counter.lane_reindex`
- `PRNG.Counter.montmory_counter_period`
- `PRNG.Counter.montmory_step_odd`
- `PRNG.Counter.odd_step_isUnit`
- `PRNG.Counter.return_iff_dvd`
- `PRNG.Counter.state_add`
- `PRNG.Counter.state_recurrence`

## Portée enregistrée

Counter-mode state recurrence and exact return times modulo 2^64 for the actual odd lane step; lane reindexing and permutation of evaluated indices. Not the LCG V2.03 or an output-period theorem.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Counter-mode Montmory engine: exact state arithmetic, distinct from the LCG
prototype V2.03. Sources: recovered engine audit P1/P5/P6 (21 October 2026).
Theorems concern the mathematical word model. No output injectivity, compiler
correctness, independence or cryptographic security follows automatically.
-/

namespace PRNG.Counter

def state (m : ℕ) (seed step : ZMod m) (n : ℕ) : ZMod m := seed + n * step

theorem state_recurrence (m : ℕ) (seed step : ZMod m) (n : ℕ) :
    state m seed step (n + 1) = state m seed step n + step := by
  simp only [state, Nat.cast_add, Nat.cast_one]
  ring

theorem state_add (m : ℕ) (seed step : ZMod m) (n k : ℕ) :
    state m seed step (n + k) = state m (state m seed step n) step k := by
  simp only [state, Nat.cast_add]
  ring

/-- A unit step returns to its starting state exactly at multiples of m. -/
theorem return_iff_dvd (m : ℕ) (seed : ZMod m) (step : (ZMod m)ˣ) (n : ℕ) :
    state m seed step n = seed ↔ m ∣ n := by
  rw [state, add_right_eq_self]
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd n m]
  constructor
  · intro h
    have h' := congrArg (fun x : ZMod m => x * ↑(step⁻¹)) h
    simpa [mul_assoc] using h'
  · intro h
    simp [h]

theorem odd_step_isUnit (w d : ℕ) (hd : Odd d) :
    IsUnit (d : ZMod (2 ^ w)) := by
  exact (ZMod.isUnit_iff_coprime d (2 ^ w)).mpr (hd.coprime_two_right.pow_right w)

theorem montmory_step_odd (lane : ℕ) : Odd (11400714819323198485 + 2 * lane) := by
  exact ⟨5700357409661599242 + lane, by omega⟩

theorem montmory_counter_period (seed : ZMod (2^64)) (lane n : ℕ) :
    state (2^64) seed (11400714819323198485 + 2 * lane : ℕ) n = seed ↔
      2^64 ∣ n := by
  obtain ⟨u, hu⟩ := odd_step_isUnit 64 _ (montmory_step_odd lane)
  rw [← hu]
  exact return_iff_dvd _ seed u n

/-- Every unit-step lane is a reindexing of the same state set. -/
theorem lane_reindex (m : ℕ) (seed : ZMod m) (d e : (ZMod m)ˣ) (n : ZMod m) :
    seed + (n * ↑d * ↑(e⁻¹)) * ↑e = seed + n * ↑d := by
  simp [mul_assoc]

/-- A pointwise stream depends on logical indices, independently of evaluation order. -/
theorem evaluation_order (α β : Type*) (output : α → β) (indices : List α)
    (reordered : List α) (h : indices.Perm reordered) :
    (indices.map output).Perm (reordered.map output) := by
  exact h.map output

end PRNG.Counter
````
