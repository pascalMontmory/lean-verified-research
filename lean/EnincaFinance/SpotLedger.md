# EnincaFinance/SpotLedger — source et preuves en Markdown

[Source Lean](SpotLedger.lean) · [Formules et portée](../../docs/eninca-finance.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `a2dced90740cc0360bebd083e32ffe3a6caa049c1a49ece121e9ad2f879864d4`.
- Déclarations de ce fichier dans le catalogue : **4**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaFinance.Spot.fee_once`
- `EnincaFinance.Spot.balance_reduction`
- `EnincaFinance.Spot.value_reduction`
- `EnincaFinance.Spot.closed_threshold`

## Portée enregistrée

Constructed ten-movement journal on four distinct assets over real numbers. Fee slots counted once, balances and valuation reduced. Closed threshold requires resellable\>0 and sellQuoteRate\<1. No platform decoder, state witness, liquidity or completeness proof.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
EF-005, internal accounting specification v1, not a platform transcription.
Source: ef-src-internal-ef005-spot-v1, EF-005-spot-v1.md, S1-S4.
Four distinct assets, ten elementary movements, six separate fee slots.
No assertion about raw decoding, authentic balances, rounding or liquidity.
-/
namespace EnincaFinance
namespace Spot

inductive Asset where
  | base | quote | buyCommission | sellCommission
  deriving DecidableEq

inductive Fee where
  | buyBase | buyQuote | buyThird | sellBase | sellQuote | sellThird
  deriving DecidableEq

structure Movement where
  asset : Asset
  amount : ℝ
  fee : Option Fee

structure Terms where
  acquired : ℝ
  buyPrice : ℝ
  sellPrice : ℝ
  buyBaseRate : ℝ
  buyQuoteRate : ℝ
  sellBaseFee : ℝ
  sellQuoteRate : ℝ
  buyThirdFee : ℝ
  sellThirdFee : ℝ
  buyFx : ℝ
  sellFx : ℝ

/-- X available for sale after acquisition fee and reserved sale fee in X. -/
def resellable (t : Terms) : ℝ :=
  t.acquired * (1 - t.buyBaseRate) - t.sellBaseFee

/-- Costs in Q not already accounted for by reduced X or net sale proceeds. -/
def cost (t : Terms) : ℝ :=
  t.acquired * t.buyPrice * (1 + t.buyQuoteRate) +
    t.buyThirdFee * t.buyFx + t.sellThirdFee * t.sellFx

/-- Additional fees only: principal amounts must exclude these six fee slots. -/
def journal (t : Terms) (sold : ℝ) : List Movement :=
  [⟨.base, t.acquired, none⟩,
   ⟨.quote, -(t.acquired * t.buyPrice), none⟩,
   ⟨.base, -(t.acquired * t.buyBaseRate), some .buyBase⟩,
   ⟨.quote, -(t.acquired * t.buyPrice * t.buyQuoteRate), some .buyQuote⟩,
   ⟨.buyCommission, -t.buyThirdFee, some .buyThird⟩,
   ⟨.base, -sold, none⟩,
   ⟨.quote, sold * t.sellPrice, none⟩,
   ⟨.base, -t.sellBaseFee, some .sellBase⟩,
   ⟨.quote, -(sold * t.sellPrice * t.sellQuoteRate), some .sellQuote⟩,
   ⟨.sellCommission, -t.sellThirdFee, some .sellThird⟩]

def balance : List Movement → Asset → ℝ
  | [], _ => 0
  | m :: ms, a => (if m.asset = a then m.amount else 0) + balance ms a

def rate (t : Terms) (mark : ℝ) : Asset → ℝ
  | .base => mark
  | .quote => 1
  | .buyCommission => t.buyFx
  | .sellCommission => t.sellFx

def value (t : Terms) (mark : ℝ) : List Movement → ℝ
  | [] => 0
  | m :: ms => m.amount * rate t mark m.asset + value t mark ms

/-- Each fee slot occurs once in this constructed journal; no raw deduplication claim. -/
theorem fee_once (t : Terms) (sold : ℝ) (f : Fee) :
    ((journal t sold).map Movement.fee).count (some f) = 1 := by
  cases f <;> rfl

/-- Assetwise reduction, valid also for a partial sale or algebraic degenerate inputs. -/
theorem balance_reduction (t : Terms) (sold : ℝ) (a : Asset) :
    balance (journal t sold) a =
      match a with
      | .base => resellable t - sold
      | .quote => sold * t.sellPrice * (1 - t.sellQuoteRate) -
          t.acquired * t.buyPrice * (1 + t.buyQuoteRate)
      | .buyCommission => -t.buyThirdFee
      | .sellCommission => -t.sellThirdFee := by
  cases a <;> simp [balance, journal, resellable] <;> ring

/-- No extra subtraction of base fees: their effect is already in resellable. -/
theorem value_reduction (t : Terms) (sold mark : ℝ) :
    value t mark (journal t sold) =
      (resellable t - sold) * mark +
        sold * (1 - t.sellQuoteRate) * t.sellPrice - cost t := by
  simp [value, journal, rate, resellable, cost]
  ring

/-- Mathlib division order specialized to a closed X position with a positive denominator. -/
theorem closed_threshold (t : Terms) (mark : ℝ)
    (hqty : 0 < resellable t) (hfee : t.sellQuoteRate < 1) :
    0 ≤ value t mark (journal t (resellable t)) ↔
      cost t / (resellable t * (1 - t.sellQuoteRate)) ≤ t.sellPrice := by
  have hd : 0 < resellable t * (1 - t.sellQuoteRate) :=
    mul_pos hqty (sub_pos.mpr hfee)
  rw [value_reduction, div_le_iff hd]
  simp only [sub_self, zero_mul, zero_add]
  constructor <;> intro h <;> nlinarith

end Spot
end EnincaFinance
````
