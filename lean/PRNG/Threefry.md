# PRNG/Threefry — source et preuves en Markdown

[Source Lean](Threefry.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `47dca51eb8a4988cd927888ed95f40e4eaf37a501ca8a1e06f1762f4d757b4cc`.
- Déclarations de ce fichier dans le catalogue : **10**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `PRNG.Threefry.add_key_injective`
- `PRNG.Threefry.block20_injective`
- `PRNG.Threefry.group_mix_injective`
- `PRNG.Threefry.mix_injective`
- `PRNG.Threefry.rotate_inverse_general`
- `PRNG.Threefry.rotation_inverse`
- `PRNG.Threefry.stages_injective`
- `PRNG.Threefry.unmix_mix`
- `PRNG.Threefry.xor_cancel`
- `PRNG.Threefry.xor_fold_collision`

## Portée enregistrée

BitVec32 inverse of the ARX mix for the archived rotations, injectivity of key additions and of the 20-round 64-bit block with explicit subkeys. The 32-bit XOR fold has a collision; block injectivity does not certify the folded PRNG or cryptographic quality. Threefry is credited to Random123.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Init.Data.BitVec.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime

/-! Threefry2x32 ARX words and the eight rotations used in the archived
20-round Pallas comparison kernel. The word operations here use BitVec 32.
No proof of statistical or cryptographic quality, or of compiled TPU code. -/
namespace PRNG.Threefry

def rotation : Fin 8 → ℕ := ![13,15,26,6,17,29,16,24]

theorem xor_cancel (x y : BitVec 32) : (x ^^^ y) ^^^ y = x := by
  apply BitVec.eq_of_getLsb_eq
  intro i
  simp only [BitVec.getLsb_xor]
  change Bool.xor (Bool.xor _ _) _ = _
  cases x.getLsb i.val <;> cases y.getLsb i.val <;> rfl

theorem rotate_inverse_general (x : BitVec 32) (r : ℕ) (hr : 0 < r) (hr' : r < 32) :
    (x.rotateLeft r).rotateRight r = x := by
  apply BitVec.eq_of_getLsb_eq
  intro i
  have hi := i.isLt
  simp only [BitVec.rotateLeft, BitVec.rotateRight, BitVec.getLsb_or,
    BitVec.getLsb_shiftLeft, BitVec.getLsb_ushiftRight]
  by_cases h : i.val+r < 32
  · have h2 : r+i.val-r = i.val := by omega
    have h3 : 32 ≤ 32-r+(r+i.val) := by omega
    simp [show r+i.val < 32 by omega, show ¬ r+i.val < r by omega, h2,
      BitVec.getLsb_ge x _ h3, hi, show i.val < 32-r by omega]
  · have h1 : ¬ r+i.val < 32 := by omega
    have h2 : 32-r+(i.val-(32-r)) = i.val := by omega
    have h3 : i.val-(32-r) < r := by omega
    have h4 : 32 ≤ 32-r+(r+i.val) := by omega
    simp [h1, BitVec.getLsb_ge x _ h4, hi, show ¬ i.val < 32-r by omega,
      h3, h2]

theorem rotation_inverse (r : Fin 8) (x : BitVec 32) :
    (x.rotateLeft (rotation r)).rotateRight (rotation r) = x := by
  apply rotate_inverse_general
  · fin_cases r <;> decide
  · fin_cases r <;> decide

def mix (r : Fin 8) (s : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 :=
  (s.1+s.2, s.2.rotateLeft (rotation r) ^^^ (s.1+s.2))

def unmix (r : Fin 8) (s : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 :=
  let y := (s.2 ^^^ s.1).rotateRight (rotation r)
  (s.1-y, y)

theorem unmix_mix (r : Fin 8) (s : BitVec 32 × BitVec 32) : unmix r (mix r s) = s := by
  simp only [unmix, mix, xor_cancel, rotation_inverse, BitVec.add_sub_cancel]

theorem mix_injective (r : Fin 8) : Function.Injective (mix r) := by
  intro x y h
  have he := congrArg (unmix r) h
  simpa only [unmix_mix] using he

def addKey (key : BitVec 32 × BitVec 32) (s : BitVec 32 × BitVec 32) :=
  (s.1+key.1,s.2+key.2)

theorem add_key_injective (key : BitVec 32 × BitVec 32) : Function.Injective (addKey key) := by
  intro x y h
  have he := congrArg (fun s : BitVec 32 × BitVec 32 => (s.1-key.1,s.2-key.2)) h
  simpa only [addKey, BitVec.add_sub_cancel] using he

def keys (key : BitVec 32 × BitVec 32) : Fin 3 → BitVec 32 :=
  ![key.1,key.2,key.1 ^^^ key.2 ^^^ BitVec.ofNat 32 0x1BD11BDA]

def groupMix (g : ℕ) (s : BitVec 32 × BitVec 32) :=
  mix ⟨(4*g+3)%8, Nat.mod_lt _ (by decide)⟩
    (mix ⟨(4*g+2)%8, Nat.mod_lt _ (by decide)⟩
      (mix ⟨(4*g+1)%8, Nat.mod_lt _ (by decide)⟩
        (mix ⟨(4*g)%8, Nat.mod_lt _ (by decide)⟩ s)))

theorem group_mix_injective (g : ℕ) : Function.Injective (groupMix g) :=
  (mix_injective _).comp ((mix_injective _).comp ((mix_injective _).comp (mix_injective _)))

def subkey (key : BitVec 32 × BitVec 32) (g : ℕ) :=
  (keys key ⟨(g+1)%3, Nat.mod_lt _ (by decide)⟩,
   keys key ⟨(g+2)%3, Nat.mod_lt _ (by decide)⟩ + BitVec.ofNat 32 (g+1))

def stages (key : BitVec 32 × BitVec 32) : ℕ → (BitVec 32 × BitVec 32) → (BitVec 32 × BitVec 32)
  | 0 => id
  | g+1 => fun s => addKey (subkey key g) (groupMix g (stages key g s))

theorem stages_injective (key : BitVec 32 × BitVec 32) (n : ℕ) :
    Function.Injective (stages key n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact (add_key_injective _).comp ((group_mix_injective n).comp ih)

/-- Five groups of four ARX rounds, with the archived subkey schedule. -/
def block20 (key : BitVec 32 × BitVec 32) (counter : BitVec 32 × BitVec 32) :=
  stages key 5 (addKey key counter)

theorem block20_injective (key : BitVec 32 × BitVec 32) : Function.Injective (block20 key) :=
  (stages_injective key 5).comp (add_key_injective key)

/-- The Pallas comparison returns a 32-bit XOR fold of the 64-bit block. -/
def folded (s : BitVec 32 × BitVec 32) := s.1 ^^^ s.2

theorem xor_fold_collision :
    folded (BitVec.ofNat 32 0,BitVec.ofNat 32 0) =
      folded (BitVec.ofNat 32 1,BitVec.ofNat 32 1) := by decide

end PRNG.Threefry
````
