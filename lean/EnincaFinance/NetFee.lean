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
