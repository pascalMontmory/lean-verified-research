# PRNG/DropoutIndex — source et preuves en Markdown

[Source Lean](DropoutIndex.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `8bb21f85a5599bc1fc3e9a8a293330b1aca4a60e675cbe0521474f081b4d487f`.
- Déclarations de ce fichier dans le catalogue : **4**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.DropoutIndex.digital_shift_injective`
- `PRNG.DropoutIndex.digital_shift_inverse`
- `PRNG.DropoutIndex.no_uint64_wrap`
- `PRNG.DropoutIndex.reserved_address_injective`

## Portée enregistrée

Injectivity of two-layer reserved word addresses, explicit no-wrap condition and reversibility of the digital XOR shift used in Sobol applications. No mask independence, key-splitting semantics, Gray-code recurrence or Sobol discrepancy theorem.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.MarkovOptimization
import PRNG.Threefry

/-! Index reservation and digital XOR shift in the recovered dropout/Sobol
applications. This does not certify key splitting, mask independence or
low discrepancy of supplied direction numbers. -/
namespace PRNG.DropoutIndex

def address (base stride step layer word : ℕ) := base + (2*step+layer)*stride+word

theorem reserved_address_injective (base stride step step' layer layer' word word' : ℕ)
    (hs : 0 < stride) (hl : layer < 2) (hl' : layer' < 2)
    (hw : word < stride) (hw' : word' < stride)
    (h : address base stride step layer word = address base stride step' layer' word') :
    step = step' ∧ layer = layer' ∧ word = word' := by
  have he : PRNG.MarkovOptimization.pairCode stride (2*step+layer) word =
      PRNG.MarkovOptimization.pairCode stride (2*step'+layer') word' := by
    unfold address at h
    unfold PRNG.MarkovOptimization.pairCode
    nlinarith
  obtain ⟨hb,hww⟩ := PRNG.MarkovOptimization.pair_code_injective _ _ _ _ _ hs hw hw' he
  exact ⟨by omega, by omega, hww⟩

/-- The arithmetic result remains unwrapped when this explicit bound holds. -/
theorem no_uint64_wrap (base stride step layer word : ℕ)
    (h : address base stride step layer word < 18446744073709551616) :
    address base stride step layer word % 18446744073709551616 =
      address base stride step layer word := Nat.mod_eq_of_lt h

def digitalShift {d : ℕ} (shift value : Fin d → BitVec 32) := fun j => value j ^^^ shift j

theorem digital_shift_inverse {d : ℕ} (shift value : Fin d → BitVec 32) :
    digitalShift shift (digitalShift shift value) = value := by
  funext j
  exact PRNG.Threefry.xor_cancel _ _

theorem digital_shift_injective {d : ℕ} (shift : Fin d → BitVec 32) :
    Function.Injective (digitalShift shift) := by
  intro x y h
  have he := congrArg (digitalShift shift) h
  simpa only [digital_shift_inverse] using he

end PRNG.DropoutIndex
````
