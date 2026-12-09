import Mathlib.Data.Bool.Basic
import Mathlib.Logic.Equiv.Defs

/-!
Feistel bijection on genuine finite Boolean words, for arbitrary round function.
This verifies the algebra of the round, not pseudorandomness of a chosen F.
-/

namespace PRNG.Feistel

abbrev Word (w : ℕ) := Fin w → Bool

def xor {w : ℕ} (a b : Word w) : Word w := fun i => Bool.xor (a i) (b i)

theorem xor_cancel {w : ℕ} (a b : Word w) : xor (xor a b) b = a := by
  funext i
  change Bool.xor (Bool.xor (a i) (b i)) (b i) = a i
  cases a i <;> cases b i <;> rfl

def forward {w : ℕ} (F : Word w → Word w) (x : Word w × Word w) :=
  (x.2, xor x.1 (F x.2))

def backward {w : ℕ} (F : Word w → Word w) (x : Word w × Word w) :=
  (xor x.2 (F x.1), x.1)

theorem backward_forward {w : ℕ} (F : Word w → Word w) (x : Word w × Word w) :
    backward F (forward F x) = x := by
  simp only [forward, backward, xor_cancel]

theorem forward_backward {w : ℕ} (F : Word w → Word w) (x : Word w × Word w) :
    forward F (backward F x) = x := by
  simp only [forward, backward, xor_cancel]

def roundEquiv {w : ℕ} (F : Word w → Word w) : (Word w × Word w) ≃ (Word w × Word w) where
  toFun := forward F
  invFun := backward F
  left_inv := backward_forward F
  right_inv := forward_backward F

theorem round_bijective {w : ℕ} (F : Word w → Word w) : Function.Bijective (forward F) :=
  (roundEquiv F).bijective

theorem three_rounds_bijective {w : ℕ} (F G H : Word w → Word w) :
    Function.Bijective (forward H ∘ forward G ∘ forward F) := by
  exact (round_bijective H).comp ((round_bijective G).comp (round_bijective F))

end PRNG.Feistel
