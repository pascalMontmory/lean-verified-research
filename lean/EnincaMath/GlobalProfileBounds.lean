import EnincaMath.GlobalC1Profile
import Mathlib.Analysis.Calculus.MeanValue

/-!
EM-003/G5-R2, Bp/Ba only. Internal source v1:
docs/programs/enincamath/EM-003-global-amplitude-threshold-v1.md:162-165.
Initiative base 95cbadd30fa377444cfad203aacc2d9a5498dcd6; identical source
and G5-R1 definitions at cb1f9adadd34e3c016d6b9c59dc12913ca158f18.
No energy admissibility, G5a, supremum or physical assertion.
-/

namespace EnincaMath

/-- Bp: bounds for the actual derivative, including all four junctions. -/
theorem g5_profile_deriv_bounds (η h r : ℝ) (hη : 0 < η)
    (hr : 0 < r) (hrh : r < h) (t : ℝ) :
    0 ≤ deriv (g5Profile η h r) t ∧ deriv (g5Profile η h r) t ≤ η := by
  rw [g5_profile_deriv η h r hr hrh]
  unfold g5Slope
  split_ifs with hleft hzero hmiddle hright
  · exact ⟨le_rfl, hη.le⟩
  · have hlo : -1 ≤ t / r := (le_div_iff hr).2 (by linarith)
    have hhi : t / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hzero hr.le
    constructor
    · exact mul_nonneg hη.le (by linarith)
    · nlinarith
  · exact ⟨hη.le, le_rfl⟩
  · constructor
    · exact div_nonneg (mul_nonneg hη.le (sub_nonneg.mpr hright)) hr.le
    · apply (div_le_iff hr).2
      have : h - t ≤ r := by linarith
      exact mul_le_mul_of_nonneg_left this hη.le
  · exact ⟨le_rfl, hη.le⟩

/-- Ba: the profile lies between its two constant tails on the whole real line. -/
theorem g5_profile_bounds (η h r : ℝ) (hη : 0 < η)
    (hr : 0 < r) (hrh : r < h) (t : ℝ) :
    -η * r / 2 ≤ g5Profile η h r t ∧
      g5Profile η h r t ≤ η * h - η * r / 2 := by
  have hmono : Monotone (g5Profile η h r) :=
    monotone_of_deriv_nonneg
      (fun x => (g5_profile_hasDerivAt η h r hr hrh x).differentiableAt)
      (fun x => (g5_profile_deriv_bounds η h r hη hr hrh x).1)
  obtain ⟨hleft, _, _, hright⟩ := g5_profile_junctions η h r hr hrh
  constructor
  · by_cases ht : t ≤ -r
    · simp only [g5Profile, if_pos ht, le_refl]
    · rw [← hleft.1]
      exact hmono (le_of_not_ge ht)
  · by_cases ht : t ≤ h
    · rw [← hright.1]
      exact hmono ht
    · have h1 : ¬ t ≤ -r := by linarith
      have h2 : ¬ t ≤ 0 := by linarith
      have h3 : ¬ t ≤ h - r := by linarith
      simp only [g5Profile, if_neg h1, if_neg h2, if_neg h3, if_neg ht, le_refl]

/-- Ba consequence at the source threshold delta = eta*h. -/
theorem g5_profile_abs_le (η h r : ℝ) (hη : 0 < η)
    (hr : 0 < r) (hrh : r < h) (t : ℝ) :
    |g5Profile η h r t| ≤ η * h := by
  obtain ⟨hlo, hhi⟩ := g5_profile_bounds η h r hη hr hrh t
  have hprod : η * r ≤ η * h := mul_le_mul_of_nonneg_left hrh.le hη.le
  have hpos : 0 ≤ η * r := mul_nonneg hη.le hr.le
  apply abs_le.mpr
  constructor <;> nlinarith

end EnincaMath
