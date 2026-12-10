# EnincaFinance/FullRelease — source et preuves en Markdown

[Source Lean](FullRelease.lean) · [Formules et portée](../../docs/eninca-finance.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `dbaf99ac5fcda1538493a00e76044fe11bf5a195dd6b01cdf6e3dcd3cd83f1a8`.
- Déclarations de ce fichier dans le catalogue : **15**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `EnincaFinance.FullRelease.active_absent`
- `EnincaFinance.FullRelease.mass_split`
- `EnincaFinance.FullRelease.unknown`
- `EnincaFinance.FullRelease.replay`
- `EnincaFinance.FullRelease.underfunded`
- `EnincaFinance.FullRelease.state_idempotent`
- `EnincaFinance.FullRelease.funded_owned`
- `EnincaFinance.FullRelease.release_sound`
- `EnincaFinance.FullRelease.next_preserves`
- `EnincaFinance.FullRelease.next_frame`
- `EnincaFinance.FullRelease.run_frame`
- `EnincaFinance.FullRelease.run_preserves`
- `EnincaFinance.FullRelease.replay_after_run`
- `EnincaFinance.FullRelease.released_replay_after_run`
- `EnincaFinance.FullRelease.initialized`

## Portée enregistrée

Fixed history, sequential full release of intact reservations, Nat amounts and fixed E. mass\_split requires Unique, known active key; funded\_owned additionally initial ActiveOwned; release\_sound initial WF. Full-state idempotence and frame/replay theorems do not require WF; run\_preserves requires it. initialized reuses the existing creation theorem for D=\[\] only. No mixed lifecycle, partial settlement, fees, external funds, concurrency or durability guarantee. Candidate pending common compilation and two reviews.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaFinance.ReservationOwnership

/-!
EF006-REL-FULL: ef-src-internal-ef006-full-release-v1, v1, L2-L5;
ef-src-internal-ef006-release-consolidation-v1, v1, C2-C3.
Fixed creation history, sequential full releases of intact reservations only.
Nat atoms per asset, fixed inheritance E. No settlement, fees or external funds.
-/

namespace EnincaFinance.FullRelease

universe u v
open Reservation (Request)
open IdentifiedReservation (lookup Unique)
open ReservationOwnership (registered)

structure State (Id : Type u) (Asset : Type v) where
  core : Reservation.State Asset
  history : List (Id × Request Asset)
  released : List Id

inductive Status where
  | unknown | alreadyReleased | underfunded | released
  deriving DecidableEq, Repr

variable {Id : Type u} {Asset : Type v} [DecidableEq Id] [DecidableEq Asset]

def active (H : List (Id × Request Asset)) (D : List Id) :=
  H.filter (fun p => decide (p.1 ∉ D))

def mass (a : Asset) (H : List (Id × Request Asset)) (D : List Id) :=
  registered a (active H D)

def projection (T : State Id Asset) : IdentifiedReservation.State Id Asset :=
  ⟨T.core, active T.history T.released⟩

def ActiveOwned (E : Asset → Nat) (T : State Id Asset) : Prop :=
  ReservationOwnership.Owned E (projection T)

def WF (E : Asset → Nat) (T : State Id Asset) : Prop :=
  Reservation.Valid T.core ∧ Unique T.history ∧ T.released.Nodup ∧
  (∀ k ∈ T.released, ∃ r, lookup k T.history = some r) ∧ ActiveOwned E T

def debit (T : State Id Asset) (k : Id) (r : Request Asset) : State Id Asset :=
  ⟨{ T.core with reserved := fun a =>
      if a = r.asset then T.core.reserved a - r.amount else T.core.reserved a },
    T.history, k :: T.released⟩

/-- Lookup, terminal mark, then funding guard; the amount is taken from H. -/
def release (T : State Id Asset) (k : Id) : Status × State Id Asset :=
  match lookup k T.history with
  | none => (.unknown, T)
  | some r =>
    if k ∈ T.released then (.alreadyReleased, T)
    else if r.amount ≤ T.core.reserved r.asset then (.released, debit T k r)
    else (.underfunded, T)

def next (T : State Id Asset) (k : Id) := (release T k).2

def run (T : State Id Asset) : List Id → State Id Asset
  | [] => T
  | k :: ks => run (next T k) ks

theorem active_absent (H : List (Id × Request Asset)) (D : List Id) (k : Id)
    (hk : k ∉ H.map Prod.fst) : active H (k :: D) = active H D := by
  induction H with
  | nil => rfl
  | cons p H ih =>
    rcases p with ⟨j, r⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    have ht := ih hk.2
    simp only [active, List.filter_cons] at ht ⊢
    simp at ht
    simp [Ne.symm hk.1, ht]

/-- REL-SPLIT: exact removal follows from key uniqueness, not from balances. -/
theorem mass_split (H : List (Id × Request Asset)) (D : List Id)
    (k : Id) (r : Request Asset) (hu : Unique H)
    (hk : lookup k H = some r) (hd : k ∉ D) (a : Asset) :
    mass a H D = (if a = r.asset then r.amount else 0) + mass a H (k :: D) := by
  induction H with
  | nil => simp [lookup] at hk
  | cons p H ih =>
    rcases p with ⟨j, q⟩
    have hh : j ∉ H.map Prod.fst ∧ Unique H := by
      simpa [IdentifiedReservation.Unique] using hu
    by_cases he : k = j
    · subst j
      have hqr : q = r := by simpa [lookup] using hk
      subst q
      have ht := active_absent H D k hh.1
      simp [active] at ht
      simp [mass, active, hd, registered, ht]
    · have htail : lookup k H = some r := by simpa [lookup, he] using hk
      have hi := ih hh.2 htail
      by_cases hj : j ∈ D
      · simpa [mass, active, hj, Ne.symm he, registered] using hi
      · simpa [mass, active, hj, Ne.symm he, registered,
          Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          congrArg (fun n => (if a = q.asset then q.amount else 0) + n) hi

theorem unknown (T : State Id Asset) (k : Id) (h : lookup k T.history = none) :
    release T k = (.unknown, T) := by simp [release, h]

theorem replay (T : State Id Asset) (k : Id) (r : Request Asset)
    (h : lookup k T.history = some r) (hd : k ∈ T.released) :
    release T k = (.alreadyReleased, T) := by simp [release, h, hd]

theorem underfunded (T : State Id Asset) (k : Id) (r : Request Asset)
    (h : lookup k T.history = some r) (hd : k ∉ T.released)
    (hq : T.core.reserved r.asset < r.amount) :
    release T k = (.underfunded, T) := by
  simp [release, h, hd, Nat.not_le.mpr hq]

/-- REL-STATE holds for all inputs, including malformed ones. Status may change. -/
theorem state_idempotent (T : State Id Asset) (k : Id) :
    next (next T k) k = next T k := by
  cases hk : lookup k T.history with
  | none => simp [next, release, hk]
  | some r =>
    by_cases hd : k ∈ T.released
    · simp [next, release, hk, hd]
    · by_cases hq : r.amount ≤ T.core.reserved r.asset
      · simp [next, release, hk, hd, hq, debit]
      · simp [next, release, hk, hd, hq]

/-- Funding and active ownership are derived without assuming Valid. -/
theorem funded_owned (E : Asset → Nat) (T : State Id Asset) (k : Id)
    (r : Request Asset) (hu : Unique T.history) (ho : ActiveOwned E T)
    (hk : lookup k T.history = some r) (hd : k ∉ T.released) :
    r.amount ≤ T.core.reserved r.asset ∧ ActiveOwned E (debit T k r) := by
  have hs := mass_split T.history T.released k r hu hk hd
  change ∀ a, T.core.reserved a = E a + mass a T.history T.released at ho
  have hown := ho r.asset
  have hsplit := hs r.asset
  simp only [ite_true, eq_self_iff_true] at hsplit
  constructor
  · omega
  · intro a
    change (if a = r.asset then T.core.reserved a - r.amount else T.core.reserved a) =
      E a + mass a T.history (k :: T.released)
    have ha := ho a
    have hm := hs a
    by_cases he : a = r.asset <;> simp only [he, ite_true, ite_false] at * <;> omega

/-- REL-SOUND, including exact debit, availability and the full frame. -/
theorem release_sound (E : Asset → Nat) (T : State Id Asset) (k : Id)
    (r : Request Asset) (hw : WF E T)
    (hk : lookup k T.history = some r) (hd : k ∉ T.released) :
    release T k = (.released, debit T k r) ∧ WF E (debit T k r) ∧
    (debit T k r).history = T.history ∧
    (∀ a, (debit T k r).core.balance a = T.core.balance a) ∧
    (debit T k r).core.reserved r.asset + r.amount = T.core.reserved r.asset ∧
    Reservation.available (debit T k r).core r.asset =
      Reservation.available T.core r.asset + r.amount ∧
    (∀ a, a ≠ r.asset →
      (debit T k r).core.reserved a = T.core.reserved a ∧
      Reservation.available (debit T k r).core a = Reservation.available T.core a) := by
  rcases hw with ⟨hv, hu, hn, hm, ho⟩
  obtain ⟨hq, ho'⟩ := funded_owned E T k r hu ho hk hd
  have hv' : Reservation.Valid (debit T k r).core := by
    intro a
    have h := hv a
    simp only [debit]
    split <;> omega
  have hm' : ∀ j ∈ (debit T k r).released, ∃ q, lookup j (debit T k r).history = some q := by
    intro j hj
    rcases List.mem_cons.mp hj with he | he
    · subst j; exact ⟨r, hk⟩
    · exact hm j he
  refine ⟨by simp [release, hk, hd, hq],
    ⟨hv', hu, List.nodup_cons.mpr ⟨hd, hn⟩, hm', ho'⟩,
    rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [debit, ite_true, eq_self_iff_true]; omega
  · have h := hv r.asset
    simp only [Reservation.available, debit, ite_true, eq_self_iff_true]
    omega
  · intro a ha
    simp [debit, Reservation.available, ha]

theorem next_preserves (E : Asset → Nat) (T : State Id Asset) (k : Id)
    (hw : WF E T) : WF E (next T k) := by
  cases hk : lookup k T.history with
  | none => simpa [next, release, hk] using hw
  | some r =>
    by_cases hd : k ∈ T.released
    · simpa [next, release, hk, hd] using hw
    · obtain ⟨hs, hw', _⟩ := release_sound E T k r hw hk hd
      simpa [next, hs] using hw'

theorem next_frame (T : State Id Asset) (k : Id) :
    (next T k).history = T.history ∧
    (∀ a, (next T k).core.balance a = T.core.balance a) ∧
    (∀ j ∈ T.released, j ∈ (next T k).released) := by
  cases hk : lookup k T.history with
  | none => simp [next, release, hk]
  | some r =>
    by_cases hd : k ∈ T.released
    · simp [next, release, hk, hd]
    · by_cases hq : r.amount ≤ T.core.reserved r.asset <;>
        simp [next, release, hk, hd, hq, debit]
      intro j hj
      exact Or.inr hj

/-- REL-HISTORY frame, without well-formedness assumptions. -/
theorem run_frame (T : State Id Asset) (ks : List Id) :
    (run T ks).history = T.history ∧
    (∀ a, (run T ks).core.balance a = T.core.balance a) ∧
    (∀ j ∈ T.released, j ∈ (run T ks).released) := by
  induction ks generalizing T with
  | nil => exact ⟨rfl, fun _ => rfl, fun _ h => h⟩
  | cons k ks ih =>
    obtain ⟨hh, hb, hd⟩ := next_frame T k
    obtain ⟨hh', hb', hd'⟩ := ih (next T k)
    exact ⟨hh'.trans hh, fun a => (hb' a).trans (hb a), fun j hj => hd' j (hd j hj)⟩

theorem run_preserves (E : Asset → Nat) (T : State Id Asset) (ks : List Id)
    (hw : WF E T) : WF E (run T ks) := by
  induction ks generalizing T with
  | nil => exact hw
  | cons k _ks ih => exact ih (next T k) (next_preserves E T k hw)

theorem replay_after_run (T : State Id Asset) (ks : List Id) (k : Id)
    (r : Request Asset) (hk : lookup k T.history = some r) (hd : k ∈ T.released) :
    release (run T ks) k = (.alreadyReleased, run T ks) := by
  obtain ⟨hh, _, hm⟩ := run_frame T ks
  apply replay _ k r
  · simpa [hh] using hk
  · exact hm k hd

/-- A successful release remains terminal after arbitrary release-only calls. -/
theorem released_replay_after_run (T U : State Id Asset) (ks : List Id) (k : Id)
    (hs : release T k = (.released, U)) :
    release (run U ks) k = (.alreadyReleased, run U ks) := by
  cases hk : lookup k T.history with
  | none => simp [release, hk] at hs
  | some r =>
    by_cases hd : k ∈ T.released
    · simp [release, hk, hd] at hs
    · by_cases hq : r.amount ≤ T.core.reserved r.asset
      · have he : debit T k r = U := by simpa [release, hk, hd, hq] using hs
        subst U
        apply replay_after_run _ ks k r
        · exact hk
        · exact List.mem_cons_self _ _
      · simp [release, hk, hd, hq] at hs

/-- Reuse the established creation theorem only at the D=[] boundary. -/
theorem initialized (s : Reservation.State Asset)
    (calls : List (Id × Request Asset)) (hv : Reservation.Valid s) :
    let S := IdentifiedReservation.run ⟨s, []⟩ calls
    WF s.reserved (⟨S.core, S.entries, []⟩ : State Id Asset) := by
  obtain ⟨hv', hu, _, ho⟩ := ReservationOwnership.run_from_empty s calls hv
  refine ⟨hv', hu, List.nodup_nil, ?_, ?_⟩
  · simp
  · simpa [ActiveOwned, projection, active] using ho

end EnincaFinance.FullRelease
````
