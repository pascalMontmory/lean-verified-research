# PRNG/WideMultiply — source et preuves en Markdown

[Source Lean](WideMultiply.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `70d2822da5832e8fc13874a6ef82e940c0630c53be7debad2f4f7055417f36e9`.
- Déclarations de ce fichier dans le catalogue : **4**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.WideMultiply.high_eq_quotient`
- `PRNG.WideMultiply.intermediate_bounds`
- `PRNG.WideMultiply.low_part_bound`
- `PRNG.WideMultiply.partial_product_decomposition`

## Portée enregistrée

Exact natural-number decomposition of portable 16-bit partial products, high-word quotient and bounds on t/u for 16-bit limbs. No whole-program compiler equivalence.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.PallasArithmetic
import Mathlib.Tactic.Linarith

/-! Portable 16-bit partial products used by the uint32-pair Montmory port.
This proves natural-number arithmetic and bounds, not compiler lowering. -/
namespace PRNG.WideMultiply

def mid (a0 a1 b0 : ℕ) := a1*b0 + a0*b0/65536
def upper (a0 a1 b0 b1 : ℕ) := a0*b1 + mid a0 a1 b0 % 65536
def high (a0 a1 b0 b1 : ℕ) := a1*b1 + mid a0 a1 b0/65536 + upper a0 a1 b0 b1/65536

theorem partial_product_decomposition (a0 a1 b0 b1 : ℕ) :
    (a0+65536*a1)*(b0+65536*b1) =
      a0*b0%65536 + 65536*(upper a0 a1 b0 b1%65536) +
        4294967296*high a0 a1 b0 b1 := by
  have h0 := Nat.mod_add_div (a0*b0) 65536
  have h1 := Nat.mod_add_div (mid a0 a1 b0) 65536
  have h2 := Nat.mod_add_div (upper a0 a1 b0 b1) 65536
  unfold high
  dsimp [mid,upper] at *
  nlinarith

theorem low_part_bound (a0 a1 b0 b1 : ℕ) :
    a0*b0%65536 + 65536*(upper a0 a1 b0 b1%65536) < 4294967296 := by omega

theorem high_eq_quotient (a0 a1 b0 b1 : ℕ) :
    high a0 a1 b0 b1 = ((a0+65536*a1)*(b0+65536*b1))/4294967296 := by
  have h := partial_product_decomposition a0 a1 b0 b1
  have hb := low_part_bound a0 a1 b0 b1
  omega

theorem intermediate_bounds (a0 a1 b0 b1 : ℕ)
    (ha0 : a0 < 65536) (ha1 : a1 < 65536)
    (hb0 : b0 < 65536) (hb1 : b1 < 65536) :
    mid a0 a1 b0 < 4294967296 ∧ upper a0 a1 b0 b1 < 4294967296 := by
  have h00 : a0*b0 ≤ 65535*65535 := Nat.mul_le_mul (by omega) (by omega)
  have h10 : a1*b0 ≤ 65535*65535 := Nat.mul_le_mul (by omega) (by omega)
  have h01 : a0*b1 ≤ 65535*65535 := Nat.mul_le_mul (by omega) (by omega)
  unfold mid upper
  omega

end PRNG.WideMultiply
````
