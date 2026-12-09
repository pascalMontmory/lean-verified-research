import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Source: Petit et al., EPJC 84:1226 (2024), p. 16, equations (92a) and (93).
The scalar s stands for sin(theta); no derivative or tensor equation is assumed.
Matrix components are in the printed coordinate basis (x^0, u, theta, phi).
-/

namespace JanusAudit

noncomputable def flrwMetric (a u k s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -(a ^ 2) / (1 - k * u ^ 2),
    -(a ^ 2) * u ^ 2, -(a ^ 2) * u ^ 2 * s ^ 2]

/-- Exact determinant of the coordinate matrix transcribed from (92a). -/
theorem flrw_determinant (a u k s : ℝ) :
    (flrwMetric a u k s).det = -(a ^ 6 * u ^ 4 * s ^ 2) / (1 - k * u ^ 2) := by
  simp [flrwMetric, Matrix.det_diagonal, Fin.prod_univ_succ]
  ring

/-- A regular chart point with a=1, u=2, k=-1, sin(theta)=1. -/
theorem flrw_regular_counterexample :
    1 - (-1 : ℝ) * (2 : ℝ) ^ 2 ≠ 0 ∧
    (flrwMetric 1 2 (-1) 1).det = -(16 / 5 : ℝ) ∧
    (flrwMetric 1 2 (-1) 1).det ≠ -(1 : ℝ) ^ 6 * (1 : ℝ) ^ 2 := by
  norm_num [flrw_determinant]

/-- The omitted coordinate factor cancels in a ratio with common u,k,s.
This bounds the consequence of the local discrepancy; it does not check the
square-root coupling, field equations, or an empirical cosmology. -/
theorem flrw_determinant_ratio (a b u k s : ℝ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hs : s ≠ 0) (hchart : 1 - k * u ^ 2 ≠ 0) :
    (flrwMetric b u k s).det / (flrwMetric a u k s).det = (b / a) ^ 6 := by
  rw [flrw_determinant, flrw_determinant]
  field_simp [ha, hu, hs, hchart]
  ring

end JanusAudit
