import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
Source: Petit, D'Agostini, Debergh, Progress in Physics 15(1) (2019),
PDF p.6 / printed p.43 (30), PDF p.7 / printed p.44 (40)-(43).
source_id: src-2019-consistency; corpus_id: doc-8a250055ba4c.
PDF SHA-256: 179cc93bdb0279bfac05a0b0626b4f3dc4c733f3c139ad182aea84752e67ce0e.

Audit interpretation, not a literal transcription of a general tensor law:
the pressure prescription is left multiplication by the fixed matrix in (30).
For covariant components use T |-> A*T*A.transpose; for mixed components use
T |-> A*T*B, where B*A=1. The source displays both index conventions; neither
is silently substituted for the other. The equivariance criteria are derived
algebraic obligations. The rational boost is an audit witness, not a Janus
field solution. Transporting the extra matrix is a possible mathematical
completion, not a prescription attributed to the paper or a physical validation.
-/

namespace JanusAudit

noncomputable section

abbrev PressureMatrix := Matrix (Fin 4) (Fin 4) ℝ

def pressureSignMatrix : PressureMatrix := Matrix.diagonal ![1, -1, -1, -1]

def pressureLeft (P T : PressureMatrix) : PressureMatrix := P * T

def pressureCongruence (A T : PressureMatrix) : PressureMatrix :=
  A * T * A.transpose

/-- Literal diagonal sign rule only; the inputs are arbitrary real components. -/
theorem pressure_left_diagonal (e p₁ p₂ p₃ : ℝ) :
    pressureLeft pressureSignMatrix (Matrix.diagonal ![e, p₁, p₂, p₃]) =
      Matrix.diagonal ![e, -p₁, -p₂, -p₃] := by
  unfold pressureLeft pressureSignMatrix
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> simp

/-- For a fixed left multiplier, congruence equivariance is precisely commutation.
The inverse hypothesis is algebraic; no conservation or field equation is assumed. -/
theorem pressure_congruence_equivariant_iff
    (P A B : PressureMatrix) (hBA : B * A = 1) :
    (∀ T : PressureMatrix,
      pressureLeft P (pressureCongruence A T) =
        pressureCongruence A (pressureLeft P T)) ↔ P * A = A * P := by
  have ht : A.transpose * B.transpose = 1 := by
    rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one]
  constructor
  · intro h
    have hI := h 1
    simp only [pressureLeft, pressureCongruence, mul_one] at hI
    have hc := congrArg (fun M : PressureMatrix => M * B.transpose) hI
    simpa only [mul_assoc, ht, mul_one] using hc
  · intro h T
    change P * (A * T * A.transpose) = A * (P * T) * A.transpose
    calc
      P * (A * T * A.transpose) = (P * A) * T * A.transpose := by
        simp only [mul_assoc]
      _ = (A * P) * T * A.transpose := by rw [h]
      _ = A * (P * T) * A.transpose := by simp only [mul_assoc]

/-- Restricting the input to symmetric covariant matrices gives the same criterion.
Only the symmetric identity input is needed for necessity. -/
theorem pressure_symmetric_equivariant_iff
    (P A B : PressureMatrix) (hBA : B * A = 1) :
    (∀ T : PressureMatrix, T.transpose = T →
      pressureLeft P (pressureCongruence A T) =
        pressureCongruence A (pressureLeft P T)) ↔ P * A = A * P := by
  constructor
  · intro h
    have ht : A.transpose * B.transpose = 1 := by
      rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one]
    have hI := h 1 Matrix.transpose_one
    simp only [pressureLeft, pressureCongruence, mul_one] at hI
    have hc := congrArg (fun M : PressureMatrix => M * B.transpose) hI
    simpa only [mul_assoc, ht, mul_one] using hc
  · intro h T _hT
    exact (pressure_congruence_equivariant_iff P A B hBA).2 h T

/-- For symmetric P and T, the output of left multiplication is symmetric
exactly when P and T commute. This is separate from equivariance. -/
theorem pressure_left_symmetric_iff (P T : PressureMatrix)
    (hP : P.transpose = P) (hT : T.transpose = T) :
    (pressureLeft P T).transpose = pressureLeft P T ↔ P * T = T * P := by
  unfold pressureLeft
  rw [Matrix.transpose_mul, hP, hT]
  exact eq_comm

/-- The same criterion for mixed components, with both inverse identities explicit. -/
theorem pressure_mixed_equivariant_iff
    (P A B : PressureMatrix) (hBA : B * A = 1) (hAB : A * B = 1) :
    (∀ T : PressureMatrix, P * (A * T * B) = A * (P * T) * B) ↔
      P * A = A * P := by
  constructor
  · intro h
    have hI := h 1
    simp only [mul_one, hAB] at hI
    have hc := congrArg (fun M : PressureMatrix => M * A) hI
    simpa only [mul_assoc, hBA, mul_one] using hc
  · intro h T
    calc
      P * (A * T * B) = (P * A) * T * B := by simp only [mul_assoc]
      _ = (A * P) * T * B := by rw [h]
      _ = A * (P * T) * B := by simp only [mul_assoc]

/-- Transporting the multiplier as well removes this algebraic obstruction.
This completion requires additional geometric data and is not asserted by the source. -/
theorem pressure_transported_equivariant
    (P A B T : PressureMatrix) (hBA : B * A = 1) :
    pressureLeft (A * P * B) (pressureCongruence A T) =
      pressureCongruence A (pressureLeft P T) := by
  change (A * P * B) * (A * T * A.transpose) = A * (P * T) * A.transpose
  calc
    (A * P * B) * (A * T * A.transpose) =
        A * P * (B * A) * T * A.transpose := by simp only [mul_assoc]
    _ = A * (P * T) * A.transpose := by rw [hBA]; simp only [mul_one, mul_assoc]

/-- Rational boost in the time/first-space plane, with c=5/3 and s=4/3. -/
def pressureBoost : PressureMatrix :=
  !![5/3, 4/3, 0, 0; 4/3, 5/3, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

def pressureBoostInverse : PressureMatrix :=
  !![5/3, -4/3, 0, 0; -4/3, 5/3, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The witness is invertible, so it is an admissible linear coordinate change. -/
theorem pressure_boost_inverse :
    pressureBoostInverse * pressureBoost = 1 ∧
      pressureBoost * pressureBoostInverse = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pressureBoost, pressureBoostInverse, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Fin.ext_iff]

/-- It preserves the Lorentzian form diag(1,-1,-1,-1). -/
theorem pressure_boost_preserves :
    pressureBoost.transpose * pressureSignMatrix * pressureBoost =
      pressureSignMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pressureBoost, pressureSignMatrix, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.ext_iff]

/-- Exact non-equivariance already on the symmetric input T=1, in component (0,1). -/
theorem pressure_boost_defect :
    (pressureLeft pressureSignMatrix (pressureCongruence pressureBoost 1) -
      pressureCongruence pressureBoost (pressureLeft pressureSignMatrix 1)) 0 1 =
        (40 : ℝ) / 9 := by
  simp only [pressureLeft, pressureCongruence, mul_one]
  norm_num [pressureSignMatrix, pressureBoost, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_succ,
    Matrix.vecMul, Matrix.dotProduct, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff]

/-- Fixed pressure inversion is not equivariant under this Lorentz transformation. -/
theorem pressure_boost_not_equivariant :
    ¬ (∀ T : PressureMatrix,
      pressureLeft pressureSignMatrix (pressureCongruence pressureBoost T) =
        pressureCongruence pressureBoost (pressureLeft pressureSignMatrix T)) := by
  intro h
  have hd := pressure_boost_defect
  rw [h 1, sub_self] at hd
  norm_num at hd

/-- Unit-density rest dust in an orthonormal frame, used only as a local
algebraic witness. No material dynamics or field solution is asserted. -/
def pressureRestDust : PressureMatrix := Matrix.diagonal ![1, 0, 0, 0]

/-- The obstruction already occurs for rest dust: symmetric input, exact
defect -40/9 in entry (1,0), and a nonsymmetric transformed output. -/
theorem pressure_boost_dust_witness :
    pressureRestDust.transpose = pressureRestDust ∧
      (pressureLeft pressureSignMatrix (pressureCongruence pressureBoost pressureRestDust) -
        pressureCongruence pressureBoost (pressureLeft pressureSignMatrix pressureRestDust))
          1 0 = -(40 : ℝ) / 9 ∧
      (pressureLeft pressureSignMatrix
        (pressureCongruence pressureBoost pressureRestDust)).transpose ≠
        pressureLeft pressureSignMatrix (pressureCongruence pressureBoost pressureRestDust) := by
  have h01 : (pressureLeft pressureSignMatrix
      (pressureCongruence pressureBoost pressureRestDust)) 0 1 = (20 : ℝ) / 9 := by
    norm_num [pressureLeft, pressureCongruence, pressureRestDust, pressureSignMatrix,
      pressureBoost, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Matrix.vecMul, Matrix.dotProduct,
      Matrix.vecHead, Matrix.vecTail]
  have h10 : (pressureLeft pressureSignMatrix
      (pressureCongruence pressureBoost pressureRestDust)) 1 0 = -(20 : ℝ) / 9 := by
    norm_num [pressureLeft, pressureCongruence, pressureRestDust, pressureSignMatrix,
      pressureBoost, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_succ, Fin.ext_iff, Matrix.vecMul, Matrix.dotProduct,
      Matrix.vecHead, Matrix.vecTail]
  constructor
  · exact Matrix.diagonal_transpose _
  constructor
  · norm_num [pressureLeft, pressureCongruence, pressureRestDust, pressureSignMatrix,
      pressureBoost, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.ext_iff, Matrix.vecMul,
      Matrix.dotProduct, Matrix.vecHead, Matrix.vecTail]
  · intro h
    have hc := congrArg (fun M : PressureMatrix => M 0 1) h
    change (pressureLeft pressureSignMatrix
        (pressureCongruence pressureBoost pressureRestDust)) 1 0 =
      (pressureLeft pressureSignMatrix
        (pressureCongruence pressureBoost pressureRestDust)) 0 1 at hc
    rw [h01, h10] at hc
    norm_num at hc

end

end JanusAudit
