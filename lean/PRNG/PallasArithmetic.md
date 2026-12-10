# PRNG/PallasArithmetic — source et preuves en Markdown

[Source Lean](PallasArithmetic.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `6bf03e275716ca79a15a3bcd110d8da3554a10c5d69be99dcb9d74a48f4fd429`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.PallasArithmetic.specialized_high_bound`
- `PRNG.PallasArithmetic.specialized_product_exact`
- `PRNG.PallasArithmetic.tiled_index_injective`

## Portée enregistrée

Exact specialized carry for x\*(1+2\*(x mod 2)), x\<2^32, and injectivity of tiled addresses. Natural-number model; no JAX/XLA or native TPU execution proof.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Nat.Prime
import Mathlib.Tactic.Ring

/-! Arithmetic identities recovered from the TPU/Pallas optimization campaign.
Natural-number word model; no JAX/XLA compiler or TPU execution is certified.
The specialized carry formula is a Montmory optimization; Threefry was the
20-round comparison engine in this campaign. -/
namespace PRNG.PallasArithmetic

def smallLow (x : ℕ) := (x*(1+2*(x%2)))%4294967296
def smallHigh (x : ℕ) := (x/2147483648)*(x%2) + if smallLow x < x then 1 else 0

theorem specialized_product_exact (x : ℕ) (hx : x < 4294967296) :
    smallLow x + 4294967296*smallHigh x = x*(1+2*(x%2)) := by
  have hp : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases hp with h | h
  · simp [smallLow, smallHigh, h, Nat.mod_eq_of_lt hx]
  · simp only [smallLow, smallHigh, h]
    norm_num
    split_ifs <;> omega

theorem specialized_high_bound (x : ℕ) (hx : x < 4294967296) : smallHigh x ≤ 2 := by
  have h := specialized_product_exact x hx
  have hp : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases hp with hp | hp <;> simp only [hp] at h <;> omega

def tiledIndex (rows block row col : ℕ) := block*(rows*128)+row*128+col

theorem tiled_index_injective (rows b b' r r' c c' : ℕ)
    (hr : r < rows) (hr' : r' < rows) (hc : c < 128) (hc' : c' < 128)
    (h : tiledIndex rows b r c = tiledIndex rows b' r' c') :
    b = b' ∧ r = r' ∧ c = c' := by
  unfold tiledIndex at h
  have hs : r*128+c < rows*128 := by omega
  have hs' : r'*128+c' < rows*128 := by omega
  have hb : b = b' := by
    rcases lt_trichotomy b b' with hlt | heq | hlt
    · have hm := Nat.mul_le_mul_right (rows*128) (Nat.succ_le_of_lt hlt)
      simp only [Nat.succ_mul] at hm
      omega
    · exact heq
    · have hm := Nat.mul_le_mul_right (rows*128) (Nat.succ_le_of_lt hlt)
      simp only [Nat.succ_mul] at hm
      omega
  subst b'
  exact ⟨rfl, by omega, by omega⟩

end PRNG.PallasArithmetic
````
