# EnincaFinance/ReservationOwnership — source et preuves en Markdown

[Source Lean](ReservationOwnership.lean) · [Formules et portée](../../docs/eninca-finance.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `60565e1bae9083fd09d8122f1658b4939feae50e1aab794e9e81a057e35af982`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `EnincaFinance.ReservationOwnership.owned_empty`
- `EnincaFinance.ReservationOwnership.next_preserves_owned`
- `EnincaFinance.ReservationOwnership.run_preserves_owned`
- `EnincaFinance.ReservationOwnership.run_preserves`
- `EnincaFinance.ReservationOwnership.run_from_empty`

## Portée enregistrée

For arbitrary decidable Asset/Id, fixed E : Asset -\> Nat, and finite registry/calls: Owned is preserved from initial Owned, without Valid/Unique. Empty initialization sets E=initial reserved. Combined run\_preserves requires initial Valid, Unique and Owned; run\_from\_empty requires only initial Valid. Fixed inherited reserve, Nat atoms and serial finite calls through unchanged next/run only. No release, settlement, fees, adapter, eviction, concurrency, real funds or external ownership guarantee; no originality claim.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaFinance.IdentifiedReservation

/-!
EF006-OWNED / ef-eq-reservation-owned-v1.
Internal sources: ef-src-internal-ef006-identity-physical-v1, v1, P4-P5;
ef-src-internal-ef006-identity-consolidation-v1, v1, C3.
Fixed inherited reserve E; Nat atoms summed separately for each asset.
Only the existing serial next/run transitions are used. No release, settlement,
fees, adapters, eviction, concurrency or external ownership guarantee.
-/

namespace EnincaFinance.ReservationOwnership

universe u v

open Reservation (Request)
open IdentifiedReservation (State next run Unique)

variable {Id : Type u} {Asset : Type v} [DecidableEq Asset]

/-- Sum every registry entry for this asset, including zero amounts.
No sum over the asset type, and no deduplication by request content. -/
def registered (a : Asset) : List (Id × Request Asset) → Nat
  | [] => 0
  | (_, r) :: xs => (if a = r.asset then r.amount else 0) + registered a xs

/-- Initial reserves not attributed to this registry are represented by fixed E.
This is accounting coherence, not an external ownership attestation. -/
def Owned (E : Asset → Nat) (S : State Id Asset) : Prop :=
  ∀ a, S.core.reserved a = E a + registered a S.entries

/-- Empty-registry initialization allows a nonzero inherited reserve. -/
theorem owned_empty (s : Reservation.State Asset) :
    Owned s.reserved (⟨s, []⟩ : State Id Asset) := by
  intro a
  simp [registered]

variable [DecidableEq Id]

/-- Accounting coherence is preserved without requiring Valid or Unique.
Only initial coherence is assumed; the output equation is proved by cases. -/
theorem next_preserves_owned (E : Asset → Nat) (S : State Id Asset)
    (k : Id) (r : Request Asset) (h : Owned E S) :
    Owned E (next S k r) := by
  cases hk : IdentifiedReservation.lookup k S.entries with
  | some old =>
    by_cases he : old = r <;>
      simpa [next, IdentifiedReservation.step, hk, he] using h
  | none =>
    cases hr : Reservation.reserve S.core r with
    | none => simpa [next, IdentifiedReservation.step, hk, hr] using h
    | some s =>
      obtain ⟨_, hs⟩ := (Reservation.reserve_some_iff S.core s r).mp hr
      intro a
      change (next S k r).core.reserved a = E a + registered a (next S k r).entries
      simp only [next, IdentifiedReservation.step, hk, hr]
      rw [hs]
      by_cases ha : a = r.asset
      · subst a
        simp [registered, h r.asset, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · simp [registered, ha, h a]

/-- Finite calls are chained through the actual current state; E stays fixed. -/
theorem run_preserves_owned (E : Asset → Nat) (S : State Id Asset)
    (calls : List (Id × Request Asset)) (h : Owned E S) :
    Owned E (run S calls) := by
  induction calls generalizing S with
  | nil => exact h
  | cons p _calls ih =>
    exact ih (next S p.1 p.2) (next_preserves_owned E S p.1 p.2 h)

/-- Combine ownership with the existing invariant theorem, without reproving it. -/
theorem run_preserves (E : Asset → Nat) (S : State Id Asset)
    (calls : List (Id × Request Asset))
    (hv : Reservation.Valid S.core) (hu : Unique S.entries) (ho : Owned E S) :
    Reservation.Valid (run S calls).core ∧ Unique (run S calls).entries ∧
    (∀ a, (run S calls).core.balance a = S.core.balance a) ∧
    Owned E (run S calls) := by
  obtain ⟨hv', hu', hb⟩ := IdentifiedReservation.run_preserves S calls hv hu
  exact ⟨hv', hu', hb, run_preserves_owned E S calls ho⟩

/-- C3 reachable-state invariant from an empty registry and Valid initial core.
Initial coherence and key uniqueness are derived, not additional premises. -/
theorem run_from_empty (s : Reservation.State Asset)
    (calls : List (Id × Request Asset)) (hv : Reservation.Valid s) :
    let S : State Id Asset := ⟨s, []⟩
    Reservation.Valid (run S calls).core ∧ Unique (run S calls).entries ∧
    (∀ a, (run S calls).core.balance a = s.balance a) ∧
    Owned s.reserved (run S calls) := by
  exact run_preserves s.reserved ⟨s, []⟩ calls hv
    (by simp [IdentifiedReservation.Unique]) (owned_empty s)

end EnincaFinance.ReservationOwnership
````
