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
