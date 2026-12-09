import EnincaFinance.FullRelease

/-!
Reception of the ten historical exact witnesses, with unchanged declarations.
Source: ef-src-internal-ef006-full-release-v1, v1, L6 (W1-W8, W11);
ef-src-internal-ef006-release-consolidation-v1, v1, C3 (ordered marks).
Historical source retained in reports/research/eninca-finance/
20261203-ef006-full-release-lean/Checks.lean; it is not a second library module.
See ef-src-internal-ef006-full-release-reception-v1, v1, N1-N5.
Synthetic finite witnesses only; no new scientific claim or admission.
-/

namespace EnincaFinance.FullRelease.Checks

open FullRelease

-- Source: ef-src-internal-ef006-full-release-v1, v1, L6, W1-W8/W11.
-- Bool false = A, true = C. Nat 1 = k, 2 = j, 3 = h, 0 = unknown.
private def w1 : State Nat Bool :=
  ⟨⟨fun a => if a then 9 else 20, fun a => if a then 4 else 10⟩,
    [(1, ⟨false, 6⟩), (2, ⟨false, 2⟩), (3, ⟨true, 3⟩)], []⟩

theorem inherited_and_other_asset :
    (release w1 1).1 = .released ∧
    (next w1 1).core.reserved false = 4 ∧
    (next w1 1).core.reserved true = 4 ∧
    Reservation.available w1.core false = 10 ∧
    Reservation.available (next w1 1).core false = 16 ∧
    (next w1 1).history = w1.history ∧ (next w1 1).released = [1] := by decide

theorem replay_current_state :
    (run w1 [1, 2]).core.reserved false = 2 ∧
    (run w1 [1, 2]).released = [2, 1] ∧
    release (run w1 [1, 2]) 1 = (.alreadyReleased, run w1 [1, 2]) := by
  exact ⟨rfl, rfl, rfl⟩

private def zero : State Nat Bool :=
  ⟨⟨fun _ => 2, fun _ => 2⟩, [(1, ⟨false, 0⟩)], []⟩

theorem zero_closes :
    (release zero 1).1 = .released ∧ (next zero 1).released = [1] ∧
    release (next zero 1) 1 = (.alreadyReleased, next zero 1) := ⟨rfl, rfl, rfl⟩

theorem unknown_unchanged : release w1 0 = (.unknown, w1) := rfl

private def boundary : State Nat Bool :=
  ⟨⟨fun _ => 3, fun _ => 3⟩, [(1, ⟨false, 3⟩)], []⟩

theorem exact_boundary : (release boundary 1).1 = .released ∧
    (next boundary 1).core.reserved false = 0 ∧
    Reservation.available (next boundary 1).core false = 3 := by decide

private def insufficient : State Nat Bool :=
  ⟨⟨fun _ => 10, fun _ => 2⟩, [(1, ⟨false, 6⟩)], []⟩

theorem refusal_unchanged : release insufficient 1 = (.underfunded, insufficient) := rfl

private def unowned : State Nat Bool :=
  ⟨⟨fun _ => 10, fun _ => 4⟩, [(1, ⟨false, 3⟩)], []⟩

theorem guard_does_not_protect_inheritance :
    Reservation.Valid unowned.core ∧ IdentifiedReservation.Unique unowned.history ∧
    ¬ActiveOwned (fun _ => 4) unowned ∧
    (release unowned 1).1 = .released ∧ (next unowned 1).core.reserved false < 4 := by
  unfold Reservation.Valid ActiveOwned ReservationOwnership.Owned projection IdentifiedReservation.Unique
  decide

private def duplicate : State Nat Bool :=
  ⟨⟨fun _ => 10, fun a => if a then 0 else 6⟩,
    [(1, ⟨false, 3⟩), (1, ⟨false, 3⟩)], []⟩

theorem uniqueness_is_needed :
    Reservation.Valid duplicate.core ∧ ActiveOwned (fun _ => 0) duplicate ∧
    ¬IdentifiedReservation.Unique duplicate.history ∧
    (release duplicate 1).1 = .released ∧
    mass false duplicate.history [1] = 0 ∧
    (next duplicate 1).core.reserved false = 3 ∧
    ¬ActiveOwned (fun _ => 0) (next duplicate 1) := by
  unfold Reservation.Valid ActiveOwned ReservationOwnership.Owned projection IdentifiedReservation.Unique
  decide

private def insolvent : State Nat Bool :=
  ⟨⟨fun _ => 1, fun a => if a then 0 else 3⟩,
    [(1, ⟨false, 1⟩), (2, ⟨false, 2⟩)], []⟩

theorem validity_needed_for_availability :
    ActiveOwned (fun _ => 0) insolvent ∧ IdentifiedReservation.Unique insolvent.history ∧
    ¬Reservation.Valid insolvent.core ∧ (release insolvent 1).1 = .released ∧
    Reservation.available (next insolvent 1).core false ≠
      Reservation.available insolvent.core false + 1 := by
  unfold Reservation.Valid ActiveOwned ReservationOwnership.Owned projection IdentifiedReservation.Unique
  decide

-- Source: ef-src-internal-ef006-release-consolidation-v1, v1, C3.
theorem release_order_is_not_full_state_commutation :
    (run w1 [1, 2]).released ≠ (run w1 [2, 1]).released := by decide

end EnincaFinance.FullRelease.Checks
