# EnincaFinance/NetFee — source et preuves en Markdown

[Source Lean](NetFee.lean) · [Formules et portée](../../docs/eninca-finance.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `02d56a574ebb61a4865ff41b388bd618a1fcb00e0d542cbf82a0c5c5102a43db`.
- Déclarations de ce fichier dans le catalogue : **1**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaFinance.Spot.net_fee_equivalent`

## Portée enregistrée

Same-asset net versus separate fee, real arithmetic and common valuation rate; arbitrary suffix. All balances and valuation preserved, not metadata. No platform correspondence.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaFinance.SpotLedger

/-!
EF-005 consolidation, internal specification ef-src-internal-ef005-net-fee-v1,
EF-005-net-fee-v1.md, C1 (EF005-N). No platform decoding or fee-tag preservation.
-/
namespace EnincaFinance.Spot

/-- Replacing a net movement by a principal and one same-asset fee preserves
all balances and the fixed-rate valuation. It does not preserve fee metadata. -/
theorem net_fee_equivalent (t : Terms) (mark principal feeAmount : ℝ)
    (asset : Asset) (tag : Fee) (rest : List Movement) :
    (∀ a, balance (⟨asset, principal - feeAmount, none⟩ :: rest) a =
      balance (⟨asset, principal, none⟩ ::
        ⟨asset, -feeAmount, some tag⟩ :: rest) a) ∧
    value t mark (⟨asset, principal - feeAmount, none⟩ :: rest) =
      value t mark (⟨asset, principal, none⟩ ::
        ⟨asset, -feeAmount, some tag⟩ :: rest) := by
  constructor
  · intro a
    by_cases h : asset = a
    · simp only [balance, h, if_true]
      ring
    · simp [balance, h]
  · simp only [value]
    ring

end EnincaFinance.Spot
````
