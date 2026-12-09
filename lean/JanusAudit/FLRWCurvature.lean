import JanusAudit.FLRW
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
Source: EPJC 84:1226 (2024), publisher PDF p.16 (92a), SHA256
40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
Derived coordinate calculations, not equations printed in the source.
Coordinates (x^0,u,theta,phi), signature +--- when 1-k*u^2>0.
We compute the inverse, the metric first derivatives, all Christoffel
coefficients, and the temporal Ricci contraction. No field equation or
matter conservation is assumed. R_00 alone does NOT yield the two dust
constraints. Coordinate formulas are definitions, not tensor bundles.
-/
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false

namespace JanusAudit

noncomputable def flrwInverse (a u k s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -(1-k*u^2)/a^2, -1/(a^2*u^2), -1/(a^2*u^2*s^2)]

noncomputable def flrwMetricJet (a v u k s c : ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![Matrix.diagonal ![0, -(2*a*v)/(1-k*u^2), -2*a*v*u^2, -2*a*v*u^2*s^2],
    Matrix.diagonal ![0, -(2*k*u*a^2)/(1-k*u^2)^2, -2*a^2*u, -2*a^2*u*s^2],
    Matrix.diagonal ![0, 0, 0, -2*a^2*u^2*s*c], 0]

/-- Coordinate Christoffel formula with the explicitly verified inverse. -/
noncomputable def flrwChristoffel (a v u k s c : ℝ) (i j l : Fin 4) : ℝ :=
  (1/2:ℝ) * ∑ m : Fin 4, flrwInverse a u k s i m *
    (flrwMetricJet a v u k s c j m l + flrwMetricJet a v u k s c l m j -
      flrwMetricJet a v u k s c m j l)

noncomputable def flrwGamma (a v u k s c : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0,0,0,0], ![0,a*v/(1-k*u^2),0,0], ![0,0,a*v*u^2,0], ![0,0,0,a*v*u^2*s^2]],
    ![![0,v/a,0,0], ![v/a,k*u/(1-k*u^2),0,0], ![0,0,-u*(1-k*u^2),0], ![0,0,0,-u*(1-k*u^2)*s^2]],
    ![![0,0,v/a,0], ![0,0,1/u,0], ![v/a,1/u,0,0], ![0,0,0,-s*c]],
    ![![0,0,0,v/a], ![0,0,0,1/u], ![0,0,0,c/s], ![v/a,1/u,c/s,0]]]

theorem flrw_inverse_mul (a u k s : ℝ) (ha : a ≠ 0) (hu : u ≠ 0)
    (hs : s ≠ 0) (hq : 1-k*u^2 ≠ 0) :
    flrwInverse a u k s * flrwMetric a u k s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flrwInverse, flrwMetric, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.diagonal, Matrix.one_apply] <;> (try field_simp [ha, hu, hs, hq]) <;> ring

/-- All 64 connection coefficients obtained from the metric first jet. -/
theorem flrw_christoffel_eq (a v u k s c : ℝ) (ha : a ≠ 0) (hu : u ≠ 0)
    (hs : s ≠ 0) (hq : 1-k*u^2 ≠ 0) :
    flrwChristoffel a v u k s c = flrwGamma a v u k s c := by
  funext i j l
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [flrwChristoffel, flrwInverse, flrwMetricJet, flrwGamma,
      Fin.sum_univ_succ, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail] <;>
    (try field_simp [ha, hu, hs, hq]) <;> ring

/-- The time jet uses actual one-variable derivatives of the metric. -/
theorem flrw_metric_time_hasDerivAt (a : ℝ → ℝ) (x v u k s : ℝ)
    (ha : HasDerivAt a v x) (i j : Fin 4) :
    HasDerivAt (fun t => flrwMetric (a t) u k s i j)
      (flrwMetricJet (a x) v u k s 0 0 i j) x := by
  fin_cases i <;> fin_cases j <;>
    simp [flrwMetric, flrwMetricJet, Matrix.diagonal] <;>
    try exact hasDerivAt_const _ _
  · convert ((ha.pow 2).neg.div_const (1-k*u^2)) using 1 <;> (try funext t) <;> dsimp <;> ring
  · convert (((ha.pow 2).neg).mul_const (u^2)) using 1 <;> (try funext t) <;> dsimp <;> ring
  · convert ((((ha.pow 2).neg).mul_const (u^2)).mul_const (s^2)) using 1 <;> (try funext t) <;> dsimp <;> ring

/-- Actual radial derivatives, at a regular radial coordinate. -/
theorem flrw_metric_radial_hasDerivAt (a u k s : ℝ)
    (hq : 1-k*u^2 ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun r => flrwMetric a r k s i j)
      (flrwMetricJet a 0 u k s 0 1 i j) u := by
  have hd : HasDerivAt (fun r : ℝ => 1-k*r^2) (-2*k*u) u := by
    convert (((hasDerivAt_id u).pow 2).const_mul k).const_sub 1 using 1 <;> (try funext t) <;> dsimp <;> ring
  fin_cases i <;> fin_cases j <;>
    simp [flrwMetric, flrwMetricJet, Matrix.diagonal] <;>
    try exact hasDerivAt_const _ _
  · convert (hasDerivAt_const u (-(a^2))).div hd hq using 1 <;> (try funext t) <;> dsimp <;> ring
  · convert ((hasDerivAt_id u).pow 2).const_mul (-(a^2)) using 1 <;> (try funext t) <;> dsimp <;> ring
  · convert (((hasDerivAt_id u).pow 2).const_mul (-(a^2))).mul_const (s^2) using 1 <;> (try funext t) <;> dsimp <;> ring

/-- Actual angular derivatives, with s=sin(theta), c=cos(theta). -/
theorem flrw_metric_angular_hasDerivAt (a u k theta : ℝ) (i j : Fin 4) :
    HasDerivAt (fun t => flrwMetric a u k (Real.sin t) i j)
      (flrwMetricJet a 0 u k (Real.sin theta) (Real.cos theta) 2 i j) theta := by
  fin_cases i <;> fin_cases j <;>
    simp [flrwMetric, flrwMetricJet, Matrix.diagonal] <;>
    try exact hasDerivAt_const _ _
  convert ((Real.hasDerivAt_sin theta).pow 2).const_mul (-(a^2)*u^2) using 1 <;> (try funext t) <;> dsimp <;> ring

/-- Coordinate partial derivative by varying one coordinate only. -/
noncomputable def flrwPartial (f : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  deriv (fun z => f (Function.update p i z)) (p i)

noncomputable def flrwMetricField (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) :=
  flrwMetric (a (p 0)) (p 1) k (Real.sin (p 2))

/-- Every entry of the first jet is an actual coordinate partial derivative.
No symbolic differentiation table is assumed. -/
theorem flrw_metric_partial (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ)
    (ha : DifferentiableAt ℝ a (p 0)) (hq : 1-k*(p 1)^2 ≠ 0)
    (d i j : Fin 4) :
    flrwPartial (fun q => flrwMetricField a k q i j) p d =
      flrwMetricJet (a (p 0)) (deriv a (p 0)) (p 1) k
        (Real.sin (p 2)) (Real.cos (p 2)) d i j := by
  fin_cases d
  · simpa [flrwPartial, flrwMetricField, flrwMetricJet] using
      (flrw_metric_time_hasDerivAt a (p 0) (deriv a (p 0)) (p 1) k
        (Real.sin (p 2)) ha.hasDerivAt i j).deriv
  · simpa [flrwPartial, flrwMetricField, flrwMetricJet] using
      (flrw_metric_radial_hasDerivAt (a (p 0)) (p 1) k (Real.sin (p 2)) hq i j).deriv
  · simpa [flrwPartial, flrwMetricField, flrwMetricJet] using
      (flrw_metric_angular_hasDerivAt (a (p 0)) (p 1) k (p 2) i j).deriv
  · simp [flrwPartial, flrwMetricField, flrwMetricJet]

/-- Christoffel formula applied directly to the coordinate metric. -/
noncomputable def flrwConnectionFromMetric (a : ℝ → ℝ) (k : ℝ)
    (p : Fin 4 → ℝ) (i j l : Fin 4) : ℝ :=
  (1/2:ℝ) * ∑ m : Fin 4,
    flrwInverse (a (p 0)) (p 1) k (Real.sin (p 2)) i m *
      (flrwPartial (fun q => flrwMetricField a k q m l) p j +
       flrwPartial (fun q => flrwMetricField a k q m j) p l -
       flrwPartial (fun q => flrwMetricField a k q j l) p m)

/-- Full connection, now linked to actual metric derivatives on a regular chart. -/
theorem flrw_connection_from_metric (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ)
    (ha : DifferentiableAt ℝ a (p 0)) (ha0 : a (p 0) ≠ 0)
    (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) (hq : 1-k*(p 1)^2 ≠ 0) :
    flrwConnectionFromMetric a k p =
      flrwGamma (a (p 0)) (deriv a (p 0)) (p 1) k
        (Real.sin (p 2)) (Real.cos (p 2)) := by
  have h := flrw_christoffel_eq (a (p 0)) (deriv a (p 0)) (p 1) k
    (Real.sin (p 2)) (Real.cos (p 2)) ha0 hu hs hq
  funext i j l
  unfold flrwConnectionFromMetric
  simp_rw [flrw_metric_partial a k p ha hq]
  exact congrFun (congrFun (congrFun h i) j) l

noncomputable def flrwGammaField (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) :=
  flrwGamma (a (p 0)) (deriv a (p 0)) (p 1) k (Real.sin (p 2)) (Real.cos (p 2))

/-- R_mn = partial_i Gamma^i_mn - partial_n Gamma^i_mi
+ Gamma^i_ij Gamma^j_mn - Gamma^i_nj Gamma^j_mi.
This sign convention matches the analytical C3 comparator. -/
noncomputable def flrwCoordinateRicci (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ)
    (m n : Fin 4) : ℝ :=
  ∑ i : Fin 4,
    (flrwPartial (fun q => flrwGammaField a k q i m n) p i -
     flrwPartial (fun q => flrwGammaField a k q i m i) p n +
     ∑ j : Fin 4, (flrwGammaField a k p i i j * flrwGammaField a k p j m n -
       flrwGammaField a k p i n j * flrwGammaField a k p j m i))

/-- A genuine curvature contraction of the computed coordinate connection.
No ODE, conservation, or field equation is assumed. The connection table
extends algebraically off the regular chart; its geometric reading uses
u!=0, sin(theta)!=0 and 1-k*u^2!=0 through flrw_christoffel_eq. -/
theorem flrw_ricci00 (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) (v w : ℝ)
    (ha : HasDerivAt a v (p 0)) (hv : HasDerivAt (deriv a) w (p 0))
    (ha0 : a (p 0) ≠ 0) :
    flrwCoordinateRicci a k p 0 0 = -3*w/a (p 0) := by
  have hd := (hv.div ha ha0).deriv
  simp only [ha.deriv] at hd
  simp [flrwCoordinateRicci, flrwPartial, flrwGammaField, flrwGamma,
    Fin.sum_univ_succ, Function.update]
  rw [hd, ha.deriv]
  field_simp [ha0]
  ring

/-- Radial Ricci component, computed with the same coordinate convention. -/
theorem flrw_ricci11 (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) (v w : ℝ)
    (ha : HasDerivAt a v (p 0)) (hv : HasDerivAt (deriv a) w (p 0))
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0) (hq : 1-k*(p 1)^2 ≠ 0) :
    flrwCoordinateRicci a k p 1 1 =
      (a (p 0)*w+2*v^2+2*k)/(1-k*(p 1)^2) := by
  have ht := (ha.mul hv).deriv
  simp [flrwCoordinateRicci, flrwPartial, flrwGammaField, flrwGamma,
    Fin.sum_univ_succ, Function.update]
  rw [ht, ha.deriv]
  field_simp [ha0, hu, hq]
  ring

end JanusAudit
