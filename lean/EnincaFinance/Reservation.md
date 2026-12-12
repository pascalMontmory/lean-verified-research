# EnincaFinance/Reservation — source et preuves en Markdown

[Source Lean](Reservation.lean) · [Formules et portée](../../docs/eninca-finance.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `ebe560f14641a9c8a739fe71fdae8cdc311eecd5b1618a93a9c272c28ed27056`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaFinance.Reservation.reserve_some_iff`
- `EnincaFinance.Reservation.reserve_none_iff`
- `EnincaFinance.Reservation.reserve_preserves`

## Portée enregistrée

Pure Nat reservation for arbitrary decidable asset type. Success preserves Valid from Valid input, all balances and other assets, with exact availability decrement. No order identity, external-state fidelity, settlement, rounding or profit claim.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Nat.Defs
import Lean.Elab.Tactic.Omega

/-!
EF-006 / mission-31222ed22edf8cbb46bf0f02: pure per-asset reservation.
Internal specification, not a transcription of exchange behaviour:
ef-src-internal-ef006-reservation-v1, EF-006-reservation-v1.md, K1-K4.
Natural numbers count indivisible units of the indexed asset. No valuation,
platform adapter, settlement, event identity or real-world balance is asserted.
-/

namespace EnincaFinance.Reservation

universe u

/-- Total owned quantity and the subset reserved locally, in atoms of each asset. -/
structure State (Asset : Type u) where
  balance : Asset → Nat
  reserved : Asset → Nat

/-- A request carries its asset; the amount is in atoms of that asset. -/
structure Request (Asset : Type u) where
  asset : Asset
  amount : Nat

/-- An input invariant, independent of the transition's output. -/
def Valid {Asset : Type u} (s : State Asset) : Prop :=
  ∀ a, s.reserved a ≤ s.balance a

def available {Asset : Type u} (s : State Asset) (a : Asset) : Nat :=
  s.balance a - s.reserved a

/-- Pure all-or-nothing reservation. `none` returns no replacement state.
Zero requests succeed. No input validity check or real order is performed. -/
def reserve {Asset : Type u} [DecidableEq Asset]
    (s : State Asset) (r : Request Asset) : Option (State Asset) :=
  if r.amount ≤ available s r.asset then
    some { s with reserved := fun a =>
      if a = r.asset then s.reserved a + r.amount else s.reserved a }
  else none

/-- Exact success semantics of the implemented function, without a solvency premise. -/
theorem reserve_some_iff {Asset : Type u} [DecidableEq Asset]
    (s s' : State Asset) (r : Request Asset) :
    reserve s r = some s' ↔
      r.amount ≤ available s r.asset ∧
      s' = { s with reserved := fun a =>
        if a = r.asset then s.reserved a + r.amount else s.reserved a } := by
  by_cases hq : r.amount ≤ available s r.asset
  · simp [reserve, hq, eq_comm]
  · simp [reserve, hq]

/-- Rejection is exactly insufficient local availability, including invalid inputs. -/
theorem reserve_none_iff {Asset : Type u} [DecidableEq Asset]
    (s : State Asset) (r : Request Asset) :
    reserve s r = none ↔ available s r.asset < r.amount := by
  unfold reserve
  split <;> simp_all

/-- Successful execution preserves solvency, all balances and other assets.
The exact availability equation is stronger than nonnegativity in `Nat`. -/
theorem reserve_preserves {Asset : Type u} [DecidableEq Asset]
    (s s' : State Asset) (r : Request Asset)
    (hs : Valid s) (h : reserve s r = some s') :
    Valid s' ∧
    (∀ a, s'.balance a = s.balance a) ∧
    s'.reserved r.asset = s.reserved r.asset + r.amount ∧
    available s' r.asset + r.amount = available s r.asset ∧
    (∀ a, a ≠ r.asset →
      s'.reserved a = s.reserved a ∧ available s' a = available s a) := by
  obtain ⟨hq, rfl⟩ := (reserve_some_iff s s' r).mp h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    dsimp
    split
    · rename_i ha
      subst a
      have hv := hs r.asset
      unfold available at hq
      omega
    · exact hs a
  · intro a
    rfl
  · simp
  · have hv := hs r.asset
    simp [available]
    unfold available at hq
    omega
  · intro a ha
    simp [available, ha]

end EnincaFinance.Reservation
````
