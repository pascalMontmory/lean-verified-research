# Transfer/CollatzCutoff — source et preuves en Markdown

[Source Lean](CollatzCutoff.lean) · [Formules et portée](../../docs/filtered-twin-primes.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `edfd7eff626c06ec1c6a8619992b82df1afb0eeaa056013682cda13d95024bd2`.
- Déclarations de ce fichier dans le catalogue : **4**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `TwinTransfer.firstHit_time_pos`
- `TwinTransfer.integer_score_iff_log_score`
- `TwinTransfer.rawFilter_iff_bounded`
- `TwinTransfer.score_time_bound`

## Portée enregistrée

Finite decision horizon and equivalence of the rational raw Collatz score with a logarithmic score. No assumption of the full Collatz conjecture.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Transfer.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace TwinTransfer

def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1)/2

def firstHit (B n t : ℕ) : Prop :=
  (collatzStep^[t]) n ≤ B ∧ ∀ s < t, B < (collatzStep^[s]) n

/-- Integer encoding of the raw score threshold a/b; interpreted for a,b>0. -/
def rawFilter (B a b n : ℕ) : Prop :=
  B < n ∧ ∃ t u : ℕ, firstHit B n t ∧ firstHit B (n+2) u ∧
    2^(a*t) ≤ n^b ∧ 2^(a*u) ≤ (n+2)^b

def boundedRawFilter (B a b H n : ℕ) : Prop :=
  B < n ∧ ∃ t ≤ H, ∃ u ≤ H,
    firstHit B n t ∧ firstHit B (n+2) u ∧
      2^(a*t) ≤ n^b ∧ 2^(a*u) ≤ (n+2)^b

/-- The threshold bounds the witness; no convergence assumption is used. -/
theorem score_time_bound {a b n t L : ℕ} (ha : 0 < a)
    (hn : n ≤ 2^L) (hscore : 2^(a*t) ≤ n^b) : t ≤ L*b/a := by
  have hp : n^b ≤ (2^L)^b := pow_le_pow_left' hn b
  have hexp : a*t ≤ L*b := by
    apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2 : ℕ))).mp
    simpa [pow_mul] using le_trans hscore hp
  exact (Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm] using hexp)

/-- Exact finite recognition for the repository's positive raw-score candidate. -/
theorem rawFilter_iff_bounded {B a b n L : ℕ} (ha : 0 < a)
    (hn : n+2 ≤ 2^L) :
    rawFilter B a b n ↔ boundedRawFilter B a b (L*b/a) n := by
  constructor
  · rintro ⟨hB, t, u, ht, hu, hst, hsu⟩
    exact ⟨hB, t, score_time_bound ha (by omega) hst,
      u, score_time_bound ha hn hsu, ht, hu, hst, hsu⟩
  · rintro ⟨hB, t, _, u, _, ht, hu, hst, hsu⟩
    exact ⟨hB, t, u, ht, hu, hst, hsu⟩

/-- First hits above B have positive time, as required by the quotient score. -/
theorem firstHit_time_pos {B n t : ℕ} (hn : B < n) (ht : firstHit B n t) :
    0 < t := by
  cases t with
  | zero => have h : n ≤ B := by simpa [firstHit] using ht
            omega
  | succ t => omega

/-- The integer encoding is exactly the original logarithmic raw score. -/
theorem integer_score_iff_log_score {a b n t : ℕ}
    (hb : 0 < b) (hn : 0 < n) (ht : 0 < t) :
    2^(a*t) ≤ n^b ↔
      (a : ℝ) / b ≤ (Real.log n / Real.log 2) / t := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : 2^(a*t) ≤ n^b ↔ (2 : ℝ)^(a*t) ≤ (n : ℝ)^b := by
    norm_cast
  rw [hcast, ← Real.log_le_log_iff (pow_pos (by norm_num) _) (pow_pos hn' _),
    Real.log_pow, Real.log_pow]
  push_cast
  rw [le_div_iff ht', div_mul_eq_mul_div, div_le_div_iff hb' hlog]
  constructor <;> intro h <;> nlinarith [h]

end TwinTransfer
````
