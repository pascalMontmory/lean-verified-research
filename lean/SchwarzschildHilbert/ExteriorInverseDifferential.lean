import SchwarzschildHilbert.ExteriorInverseRegularity

/-!
C2d only: inverse exterior differential and contracts A--D.
Source: sh-src-petit-dagostini-2015, registry version 2,
Petit--D'Agostini, MPLA 30(9), 1550051 (2015), author copy,
PDF p.3 / printed 1550051-3, equation (10).
SHA256: e6b6ba9d9347fc704a34e652a32377725e15a919d8430bc8013fe6a38c5ad7bb.
The inverse differential is audit-derived, not a printed source equation.
Adapted from the preserved C2dSupport prototype, with actual programme imports.
R and the Boolean branch are constant. Coordinates: (t,r,theta,phi).
Strict exterior hypotheses are essential; the left product also needs its branch.
No horizon, inverse metric pullback C2e, or physical validation is asserted.
-/

namespace SchwarzschildHilbert

noncomputable def exteriorInverseSlope (positive : Bool) (R r : ℝ) : ℝ :=
  if positive then
    Real.exp (r / R - 1) / (R * Real.sqrt (Real.exp (r / R - 1) ^ 2 - 1))
  else -Real.exp (r / R - 1) / (R * Real.sqrt (Real.exp (r / R - 1) ^ 2 - 1))

noncomputable def exteriorPsiDerivative (positive : Bool) (R r : ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi (fun i => if i = 1 then
    exteriorInverseSlope positive R r • ContinuousLinearMap.proj (1 : Fin 4)
    else ContinuousLinearMap.proj i)

noncomputable def exteriorInverseJacobian (positive : Bool) (R r : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, exteriorInverseSlope positive R r, 1, 1]

/-- Contract A: actual Frechet derivative, with the scalar derivative proved in C1d. -/
theorem exteriorPsi_hasFDerivAt (positive : Bool) (R : ℝ) (hR : 0 < R)
    (x : Fin 4 → ℝ) (hx : R < x 1) :
    HasFDerivAt (exteriorPsi positive R) (exteriorPsiDerivative positive R (x 1)) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  by_cases hi : i = 1
  · subst i
    cases positive
    · simpa [exteriorPsi, exteriorPsiDerivative, exteriorInverseSlope] using
        (exteriorInverseMinus_hasDerivAt R (x 1) hR hx).comp_hasFDerivAt x
          (hasFDerivAt_apply 1 x)
    · simpa [exteriorPsi, exteriorPsiDerivative, exteriorInverseSlope] using
        (exteriorInversePlus_hasDerivAt R (x 1) hR hx).comp_hasFDerivAt x
          (hasFDerivAt_apply 1 x)
  · simpa only [exteriorPsi, if_neg hi] using hasFDerivAt_apply i x

/-- Contract B: matrix action on every vector; no differentiability claim by itself. -/
theorem exteriorPsiDerivative_matrix (positive : Bool) (R r : ℝ) (v : Fin 4 → ℝ) :
    exteriorPsiDerivative positive R r v =
      (exteriorInverseJacobian positive R r).mulVec v := by
  funext i
  fin_cases i <;> simp [exteriorPsiDerivative, exteriorInverseJacobian, Matrix.mulVec_diagonal]

theorem exteriorInverseSlope_reciprocal (positive : Bool) (R r : ℝ)
    (hR : 0 < R) (hr : R < r) :
    exteriorInverseSlope positive R r =
      1 / (R * Real.tanh (if positive then exteriorInversePlus R r
        else exteriorInverseMinus R r)) := by
  cases positive
  · exact exteriorInverseMinus_derivative_eq_reciprocal R r hR hr
  · exact exteriorInversePlus_derivative_eq_reciprocal R r hR hr

/-- Contract C: J is evaluated at the selected inverse radius, K at r. -/
theorem exteriorJacobian_inverse_right (positive : Bool) (R r : ℝ)
    (hR : 0 < R) (hr : R < r) :
    exteriorJacobian R (if positive then exteriorInversePlus R r
        else exteriorInverseMinus R r) * exteriorInverseJacobian positive R r = 1 := by
  have hden : R * Real.tanh (if positive then exteriorInversePlus R r
      else exteriorInverseMinus R r) ≠ 0 := by
    cases positive
    · exact (exteriorInverse_derivative_signs R r hR hr).2.2.2.2.2.2
    · exact (exteriorInverse_derivative_signs R r hR hr).2.2.2.2.2.1
  have hrad : (R * Real.tanh (if positive then exteriorInversePlus R r
      else exteriorInverseMinus R r)) * exteriorInverseSlope positive R r = 1 := by
    rw [exteriorInverseSlope_reciprocal positive R r hR hr]
    field_simp
  rw [exteriorJacobian, exteriorInverseJacobian, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hrad]

/-- Contract D: K is evaluated at F(rho), and rho must lie on the selected branch. -/
theorem exteriorJacobian_inverse_left (positive : Bool) (R rho : ℝ) (hR : 0 < R)
    (hrho : if positive then 0 < rho else rho < 0) :
    exteriorInverseJacobian positive R (exteriorRadius R rho) * exteriorJacobian R rho = 1 := by
  have hn : rho ≠ 0 := by
    cases positive
    · exact ne_of_lt hrho
    · exact ne_of_gt hrho
  obtain ⟨hF, hden⟩ := exteriorRadius_domain R rho hR hn
  have hleft : (if positive then exteriorInversePlus R (exteriorRadius R rho)
      else exteriorInverseMinus R (exteriorRadius R rho)) = rho := by
    cases positive
    · exact exteriorInverseMinus_left R rho hR hrho
    · exact exteriorInversePlus_left R rho hR hrho
  have hrad : exteriorInverseSlope positive R (exteriorRadius R rho) *
      (R * Real.tanh rho) = 1 := by
    rw [exteriorInverseSlope_reciprocal positive R (exteriorRadius R rho) hR hF, hleft]
    field_simp
  rw [exteriorInverseJacobian, exteriorJacobian, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hrad]

end SchwarzschildHilbert
