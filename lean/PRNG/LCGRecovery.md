# PRNG/LCGRecovery — source et preuves en Markdown

[Source Lean](LCGRecovery.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `f6ac0cc1438654cef6393107b620736c2dbcf9e3dc4cd7bf946f1c7e18c0acbb`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.LCGRecovery.gap_certificate`
- `PRNG.LCGRecovery.gap_certificate_parts`
- `PRNG.LCGRecovery.minimum_witness`
- `PRNG.LCGRecovery.ordered_collision_impossible`
- `PRNG.LCGRecovery.two_outputs_injective`

## Portée enregistrée

Kernel-evaluated exhaustive certificate for all 2047 low-bit differences and universal injectivity of two exact consecutive high-bit outputs for the V2.03 constants. Not the counter/Feistel engine.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Nat.Prime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
TACM 2.0 T3: the V2.03 prototype, not the counter/Feistel engine.
Exact constants and 11 discarded low bits. The certificate is evaluated
by the Lean kernel (`decide`), without native evaluation or external oracles.
Two *exact consecutive* high-bit outputs identify the state. Decimal rounding,
unknown jumps, different increments/multipliers or other engines are not covered.
-/
namespace PRNG.LCGRecovery

def modulus : ℕ := 18446744073709551616
def multiplier : ℕ := 6364136223846793005
def increment : ℕ := 1442695040888963407
def advance (x : ℕ) : ℕ := (multiplier*x+increment)%modulus
def high (x : ℕ) : ℕ := x/2048

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem gap_certificate_parts (b : Fin 32) : ∀ d : Fin 64,
    64*b.val+d.val ≠ 0 →
    2047 < (multiplier*(64*b.val+d.val))%modulus ∧
    (multiplier*(64*b.val+d.val))%modulus < modulus-2047 := by
  fin_cases b <;> decide

theorem gap_certificate : ∀ d : Fin 2048, d.val ≠ 0 →
    2047 < (multiplier*d.val)%modulus ∧
    (multiplier*d.val)%modulus < modulus-2047 := by
  intro d hd
  have hb : d.val/64 < 32 := by omega
  have hr : d.val%64 < 64 := Nat.mod_lt _ (by decide)
  have he : 64*(d.val/64)+d.val%64 = d.val := by omega
  have h := gap_certificate_parts ⟨d.val/64, hb⟩ ⟨d.val%64, hr⟩
  dsimp only at h
  rw [he] at h
  exact h hd

theorem minimum_witness : (multiplier*200)%modulus = 1903683399539496 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem ordered_collision_impossible (x y : ℕ) (hxy : x < y)
    (hh : high x = high y) (hn : high (advance x) = high (advance y)) : False := by
  have hd : y-x < 2048 := by unfold high at hh; omega
  have hd0 : y-x ≠ 0 := by omega
  have hc := gap_certificate ⟨y-x, hd⟩ hd0
  dsimp only at hc
  have he : advance y = (advance x + (multiplier*(y-x))%modulus)%modulus := by
    unfold advance
    rw [← Nat.add_mod]
    apply congrArg (fun z : ℕ => z%modulus)
    have hxy' : x+(y-x) = y := Nat.add_sub_of_le (Nat.le_of_lt hxy)
    calc
      multiplier*y+increment = multiplier*(x+(y-x))+increment := by rw [hxy']
      _ = multiplier*x+increment+multiplier*(y-x) := by ring
  have hxbound : advance x < modulus := Nat.mod_lt _ (by decide)
  have hrbound : (multiplier*(y-x))%modulus < modulus := Nat.mod_lt _ (by decide)
  dsimp only [high] at hn
  change 2047 < (multiplier*(y-x))%modulus ∧
    (multiplier*(y-x))%modulus < 18446744073709551616-2047 at hc
  change advance x < 18446744073709551616 at hxbound
  change (multiplier*(y-x))%modulus < 18446744073709551616 at hrbound
  change advance y = (advance x + (multiplier*(y-x))%modulus)%18446744073709551616 at he
  omega

theorem two_outputs_injective (x y : ℕ)
    (hh : high x = high y) (hn : high (advance x) = high (advance y)) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim (ordered_collision_impossible x y h hh hn)
  · exact h
  · exact False.elim (ordered_collision_impossible y x h hh.symm hn.symm)

end PRNG.LCGRecovery
````
