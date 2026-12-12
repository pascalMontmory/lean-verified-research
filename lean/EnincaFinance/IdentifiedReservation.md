# EnincaFinance/IdentifiedReservation — source et preuves en Markdown

[Source Lean](IdentifiedReservation.lean) · [Formules et portée](../../docs/eninca-finance.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `4f0693c4f3feea58b7126c26d59f8c533dd0fe7a764c10f92cb77e260ec351e4`.
- Déclarations de ce fichier dans le catalogue : **15**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaFinance.IdentifiedReservation.lookup_none_iff`
- `EnincaFinance.IdentifiedReservation.replay`
- `EnincaFinance.IdentifiedReservation.conflict`
- `EnincaFinance.IdentifiedReservation.fresh_success`
- `EnincaFinance.IdentifiedReservation.fresh_failure`
- `EnincaFinance.IdentifiedReservation.fresh_success_exact`
- `EnincaFinance.IdentifiedReservation.fresh_capacity`
- `EnincaFinance.IdentifiedReservation.state_idempotent`
- `EnincaFinance.IdentifiedReservation.fresh_preserves`
- `EnincaFinance.IdentifiedReservation.step_preserves`
- `EnincaFinance.IdentifiedReservation.lookup_persists`
- `EnincaFinance.IdentifiedReservation.run_preserves`
- `EnincaFinance.IdentifiedReservation.lookup_run`
- `EnincaFinance.IdentifiedReservation.replay_after_run`
- `EnincaFinance.IdentifiedReservation.created_replay_after_run`

## Portée enregistrée

Calculable serial identified reservation on the unchanged Nat State/Request: exact branches, full-state projection idempotence, Valid and key uniqueness preservation, unchanged balances and exact availability decrement, persistent first-match associations through finite chained calls. Idempotence and lookup persistence need neither Valid nor Unique; invariant preservation needs both initial invariants. No Owned, release, eviction, durable concurrency, external funds, fees or profit claim.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaFinance.ReservationCapacity
import Mathlib.Data.List.Nodup

/-!
EF006-IDEMP-P / EF006-IDEMP-STATE, internal specifications:
ef-src-internal-ef006-identity-physical-v1, v1, P3-P5;
ef-src-internal-ef006-identity-consolidation-v1, v1, C2-C6.
Serial pure calls only. Nat atoms, fixed identity/asset scope and scales.
No eviction, ownership accounting, release, settlement or external-state claim.
-/

namespace EnincaFinance.IdentifiedReservation

universe u v

open Reservation (Request)

deriving instance DecidableEq for Reservation.Request

structure State (Id : Type u) (Asset : Type v) where
  core : Reservation.State Asset
  entries : List (Id × Request Asset)

inductive Status where
  | created | replayed | conflict | insufficient
  deriving DecidableEq, Repr

variable {Id : Type u} {Asset : Type v} [DecidableEq Id] [DecidableEq Asset]

/-- First-match lookup; no finiteness assumption on the key type. -/
def lookup (k : Id) : List (Id × Request Asset) → Option (Request Asset)
  | [] => none
  | (j, r) :: xs => if k = j then some r else lookup k xs

def Unique (xs : List (Id × Request Asset)) : Prop := (xs.map Prod.fst).Nodup

/-- Identity lookup strictly precedes capacity; only successful fresh calls insert. -/
def step (S : State Id Asset) (k : Id) (r : Request Asset) : Status × State Id Asset :=
  match lookup k S.entries with
  | some old => if old = r then (.replayed, S) else (.conflict, S)
  | none => match Reservation.reserve S.core r with
    | none => (.insufficient, S)
    | some s => (.created, ⟨s, (k, r) :: S.entries⟩)

def next (S : State Id Asset) (k : Id) (r : Request Asset) : State Id Asset :=
  (step S k r).2

/-- Sequentially chain the resulting current state, never an old snapshot. -/
def run (S : State Id Asset) : List (Id × Request Asset) → State Id Asset
  | [] => S
  | (k, r) :: calls => run (next S k r) calls

theorem lookup_none_iff (k : Id) (xs : List (Id × Request Asset)) :
    lookup k xs = none ↔ k ∉ xs.map Prod.fst := by
  induction xs with
  | nil => simp [lookup]
  | cons p xs ih =>
    rcases p with ⟨j, r⟩
    by_cases h : k = j <;> simp [lookup, h, ih]

theorem replay (S : State Id Asset) (k : Id) (r : Request Asset)
    (h : lookup k S.entries = some r) : step S k r = (.replayed, S) := by
  simp [step, h]

theorem conflict (S : State Id Asset) (k : Id) (r old : Request Asset)
    (h : lookup k S.entries = some old) (hne : old ≠ r) :
    step S k r = (.conflict, S) := by
  simp [step, h, hne]

theorem fresh_success (S : State Id Asset) (k : Id) (r : Request Asset)
    (s : Reservation.State Asset) (hk : lookup k S.entries = none)
    (hr : Reservation.reserve S.core r = some s) :
    step S k r = (.created, ⟨s, (k, r) :: S.entries⟩) := by
  simp [step, hk, hr]

theorem fresh_failure (S : State Id Asset) (k : Id) (r : Request Asset)
    (hk : lookup k S.entries = none)
    (hr : Reservation.available S.core r.asset < r.amount) :
    step S k r = (.insufficient, S) := by
  simp [step, hk, (Reservation.reserve_none_iff S.core r).mpr hr]

/-- Exact update uses the pre-existing characterization, without Valid. -/
theorem fresh_success_exact (S : State Id Asset) (k : Id) (r : Request Asset)
    (s : Reservation.State Asset) (hk : lookup k S.entries = none) :
    step S k r = (.created, ⟨s, (k, r) :: S.entries⟩) ↔
      r.amount ≤ Reservation.available S.core r.asset ∧
      s = { S.core with reserved := fun a =>
        if a = r.asset then S.core.reserved a + r.amount else S.core.reserved a } := by
  rw [← Reservation.reserve_some_iff]
  cases hr : Reservation.reserve S.core r with
  | none => simp [step, hk, hr]
  | some t => simp [step, hk, hr, eq_comm]

/-- Under Valid, a fresh key is created exactly when the capacity bound holds. -/
theorem fresh_capacity (S : State Id Asset) (k : Id) (r : Request Asset)
    (hs : Reservation.Valid S.core) (hk : lookup k S.entries = none) :
    (step S k r).1 = .created ↔
      S.core.reserved r.asset + r.amount ≤ S.core.balance r.asset := by
  rw [← Reservation.reserve_success_iff_capacity S.core r hs]
  cases hr : Reservation.reserve S.core r <;> simp [step, hk, hr]

/-- All four branches, including failed first calls; even malformed lists satisfy
this projection identity. It does not assert equality of response statuses. -/
theorem state_idempotent (S : State Id Asset) (k : Id) (r : Request Asset) :
    next (next S k r) k r = next S k r := by
  cases hk : lookup k S.entries with
  | some old =>
    by_cases he : old = r <;> simp [next, step, hk, he]
  | none =>
    cases hr : Reservation.reserve S.core r with
    | none => simp [next, step, hk, hr]
    | some s => simp [next, step, hk, hr, lookup]

/-- Created branch: the original exact decrement and frame properties. -/
theorem fresh_preserves (S : State Id Asset) (k : Id) (r : Request Asset)
    (s : Reservation.State Asset) (hs : Reservation.Valid S.core)
    (hu : Unique S.entries) (hk : lookup k S.entries = none)
    (hr : Reservation.reserve S.core r = some s) :
    Reservation.Valid s ∧ Unique ((k, r) :: S.entries) ∧
    (∀ a, s.balance a = S.core.balance a) ∧
    s.reserved r.asset = S.core.reserved r.asset + r.amount ∧
    Reservation.available s r.asset + r.amount = Reservation.available S.core r.asset ∧
    (∀ a, a ≠ r.asset → s.reserved a = S.core.reserved a ∧
      Reservation.available s a = Reservation.available S.core a) := by
  obtain ⟨hv, hb, hq, ha, ho⟩ := Reservation.reserve_preserves S.core s r hs hr
  exact ⟨hv, by simpa [Unique] using
    List.nodup_cons.mpr ⟨(lookup_none_iff k S.entries).mp hk, hu⟩,
    hb, hq, ha, ho⟩

/-- Validity, key uniqueness and balances for every branch. -/
theorem step_preserves (S : State Id Asset) (k : Id) (r : Request Asset)
    (hs : Reservation.Valid S.core) (hu : Unique S.entries) :
    Reservation.Valid (next S k r).core ∧ Unique (next S k r).entries ∧
    (∀ a, (next S k r).core.balance a = S.core.balance a) := by
  cases hk : lookup k S.entries with
  | some old =>
    by_cases he : old = r <;> simp [next, step, hk, he, hs, hu]
  | none =>
    cases hr : Reservation.reserve S.core r with
    | none => simp [next, step, hk, hr, hs, hu]
    | some s =>
      obtain ⟨hv, hu', hb, _⟩ := fresh_preserves S k r s hs hu hk hr
      simpa [next, step, hk, hr] using And.intro hv (And.intro hu' hb)

/-- No existing association is replaced, even on a conflicted request. -/
theorem lookup_persists (S : State Id Asset) (k j : Id) (r q : Request Asset)
    (h : lookup k S.entries = some r) :
    lookup k (next S j q).entries = some r := by
  cases hj : lookup j S.entries with
  | some old =>
    by_cases he : old = q <;> simp [next, step, hj, he, h]
  | none =>
    have hne : k ≠ j := by
      intro he
      subst j
      rw [hj] at h
      cases h
    cases hr : Reservation.reserve S.core q <;>
      simp [next, step, hj, hr, lookup, hne, h]

theorem run_preserves (S : State Id Asset) (calls : List (Id × Request Asset))
    (hs : Reservation.Valid S.core) (hu : Unique S.entries) :
    Reservation.Valid (run S calls).core ∧ Unique (run S calls).entries ∧
    (∀ a, (run S calls).core.balance a = S.core.balance a) := by
  induction calls generalizing S with
  | nil => exact ⟨hs, hu, fun _ => rfl⟩
  | cons p calls ih =>
    rcases p with ⟨k, r⟩
    obtain ⟨hv, hu', hb⟩ := step_preserves S k r hs hu
    obtain ⟨hv', hu'', hb'⟩ := ih (next S k r) hv hu'
    exact ⟨hv', hu'', fun a => (hb' a).trans (hb a)⟩

theorem lookup_run (S : State Id Asset) (calls : List (Id × Request Asset))
    (k : Id) (r : Request Asset) (h : lookup k S.entries = some r) :
    lookup k (run S calls).entries = some r := by
  induction calls generalizing S with
  | nil => exact h
  | cons p _calls ih => exact ih (next S p.1 p.2) (lookup_persists S k p.1 r p.2 h)

/-- Replaying after arbitrary intervening calls returns the whole CURRENT state. -/
theorem replay_after_run (S : State Id Asset) (calls : List (Id × Request Asset))
    (k : Id) (r : Request Asset) (h : lookup k S.entries = some r) :
    step (run S calls) k r = (.replayed, run S calls) :=
  replay _ k r (lookup_run S calls k r h)

theorem created_replay_after_run (S : State Id Asset)
    (calls : List (Id × Request Asset)) (k : Id) (r : Request Asset)
    (s : Reservation.State Asset) (hk : lookup k S.entries = none)
    (hr : Reservation.reserve S.core r = some s) :
    step (run (next S k r) calls) k r = (.replayed, run (next S k r) calls) := by
  apply replay_after_run
  simp [next, step, hk, hr, lookup]

end EnincaFinance.IdentifiedReservation
````
