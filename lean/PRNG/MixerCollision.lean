import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum

/-! Counter-mode output mixer P3: explicit word collisions, checked by Lean.
Natural numbers implement unsigned 64-bit multiplication by reduction modulo
2^64. This is a mathematical word model, not verification of compiled C.
The exhaustive 2066-preimage mantissa count P4 is not claimed here. -/
namespace PRNG.MixerCollision

def wordModulus : ℕ := 2^64
def xorShift (x h : ℕ) : ℕ := Nat.xor x (x / 2^h)
def baseMix (x : ℕ) : ℕ :=
  let x := xorShift x 32
  let x := xorShift x 25
  let x := (x * 0xA24BAED496EE9B5F) % wordModulus
  let x := xorShift x 28
  let x := (x * 0x9FB21C651E98DF25) % wordModulus
  xorShift x 27
def rotateRight (x r : ℕ) : ℕ :=
  Nat.lor (x / 2^r) ((x*2^(64-r))%wordModulus)
def mixer (x : ℕ) : ℕ := rotateRight (baseMix x) (x/2^59)

set_option maxRecDepth 10000 in
theorem four_preimages :
    mixer 0x189da44d5bb5734c = 7 ∧
    mixer 0x63408dd79b3fd590 = 7 ∧
    mixer 0x8abd642d2d15ccec = 7 ∧
    mixer 0xf3f0c11c862f9315 = 7 := by decide

theorem mixer_not_injective : ¬ Function.Injective mixer := by
  intro h
  have he := h (four_preimages.1.trans four_preimages.2.1.symm)
  norm_num at he

theorem distinct_word_inputs :
    0x189da44d5bb5734c < wordModulus ∧ 0x63408dd79b3fd590 < wordModulus ∧
    (0x189da44d5bb5734c:ℕ) ≠ 0x63408dd79b3fd590 := by decide

end PRNG.MixerCollision
