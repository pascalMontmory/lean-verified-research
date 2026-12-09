import EnincaFinance.Reservation

/-!
EF-006 reservation consolidation, internal specification:
ef-src-internal-ef006-reservation-consolidation-v1,
EF-006-reservation-consolidation-v1.md, C2 / EF006-RES-CAP.
The original transition is retained. The capacity characterization requires
Valid input; it is not an initializer, an idempotence proof or a platform model.
-/

namespace EnincaFinance.Reservation

universe u

/-- On a Valid input, the implemented availability guard succeeds exactly when
the new reserved amount fits in the total balance. -/
theorem reserve_success_iff_capacity {Asset : Type u} [DecidableEq Asset]
    (s : State Asset) (r : Request Asset) (hs : Valid s) :
    (∃ s', reserve s r = some s') ↔
      s.reserved r.asset + r.amount ≤ s.balance r.asset := by
  have hv := hs r.asset
  constructor
  · rintro ⟨s', h⟩
    have hq := ((reserve_some_iff s s' r).mp h).1
    unfold available at hq
    omega
  · intro hc
    have hq : r.amount ≤ available s r.asset := by
      unfold available
      omega
    exact ⟨_, (reserve_some_iff _ _ _).mpr ⟨hq, rfl⟩⟩

end EnincaFinance.Reservation
