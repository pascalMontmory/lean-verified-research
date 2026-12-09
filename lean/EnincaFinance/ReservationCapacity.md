# EnincaFinance/ReservationCapacity — source et preuves en Markdown

[Source Lean](ReservationCapacity.lean) · [Formules et portée](../../docs/eninca-finance.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `a4eaa51307bae636b0adb1d0553543bb75838f51ba6ff9e0cc05668a7b1933c8`.
- Déclarations de ce fichier dans le catalogue : **1**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `EnincaFinance.Reservation.reserve_success_iff_capacity`

## Portée enregistrée

Exact success/capacity equivalence for the actual reserve function on Valid Nat states; no external initialization, identity or settlement claim.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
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
````
