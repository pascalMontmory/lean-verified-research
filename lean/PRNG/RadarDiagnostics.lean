import PRNG.FiniteLaw
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.FieldSimp

/-! Real finite correlation formulas used by the API radar/PRNG diagnostics.
ISLR below is the API's absolute-amplitude sum, not a squared-energy ratio.
Floating-point FFTs and a chi-square reference distribution are not certified. -/
open scoped BigOperators
namespace PRNG.RadarDiagnostics

noncomputable def correlation {ι : Type*} [Fintype ι] (x y : ι → ℝ) := ∑ i, x i*y i
noncomputable def energy {ι : Type*} [Fintype ι] (x : ι → ℝ) := ∑ i, x i^2

noncomputable def peak {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |r i|)
noncomputable def pslr {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) (E : ℝ) := peak r / |E|
noncomputable def islr {ι : Type*} [Fintype ι] (r : ι → ℝ) (E : ℝ) := (∑ i, |r i|)/|E|

theorem zero_lag_energy {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    correlation x x = energy x := by simp [correlation,energy,pow_two]

theorem energy_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem correlation_cauchy_schwarz {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    (correlation x y)^2 ≤ energy x*energy y := by
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

theorem correlation_scale {ι : Type*} [Fintype ι] (x y : ι → ℝ) (a : ℝ) :
    correlation (fun i => a*x i) (fun i => a*y i) = a^2*correlation x y := by
  unfold correlation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem peak_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) : 0 ≤ peak r := by
  let i : ι := Classical.choice inferInstance
  exact (abs_nonneg (r i)).trans (Finset.le_sup' (fun j => |r j|) (Finset.mem_univ i))

theorem pslr_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) (E : ℝ) :
    0 ≤ pslr r E := div_nonneg (peak_nonneg r) (abs_nonneg E)

theorem islr_nonneg {ι : Type*} [Fintype ι] (r : ι → ℝ) (E : ℝ) :
    0 ≤ islr r E := div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (r i)) (abs_nonneg E)

theorem pslr_le_islr {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) (E : ℝ) :
    pslr r E ≤ islr r E := by
  apply div_le_div_of_nonneg_right _ (abs_nonneg E)
  apply (Finset.sup'_le_iff Finset.univ_nonempty (fun j => |r j|)).mpr
  intro i _
  exact Finset.single_le_sum (fun j _ => abs_nonneg (r j)) (Finset.mem_univ i)

theorem ratio_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (E : ℝ) (hE : E ≠ 0) (hr : ∀ i, |r i| ≤ |E|) :
    pslr r E ≤ 1 ∧ islr r E ≤ Fintype.card ι := by
  have hpos : 0 < |E| := abs_pos.mpr hE
  constructor
  · apply (div_le_iff hpos).mpr
    simpa only [one_mul] using (Finset.sup'_le_iff Finset.univ_nonempty (fun j => |r j|)).mpr (fun i _ => hr i)
  · apply (div_le_iff hpos).mpr
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
    simpa using hs

theorem zero_energy_convention {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) :
    pslr r 0 = 0 ∧ islr r 0 = 0 := by simp [pslr,islr]

/-- The two periodogram scales differ by fs² even before one-sided doubling. -/
theorem periodogram_scale_relation (fs N power : ℝ) (hfs : fs ≠ 0) (hN : N ≠ 0) :
    (fs/N)*power = fs^2*(power/(fs*N)) := by field_simp; ring

end PRNG.RadarDiagnostics
