# Evolution

[Source](Evolution.lean) · [Guide](../../README.md)

~~~lean
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace EnincaVortex.Evolution
noncomputable section
open Real

open Filter Topology
def Q (x z : ℝ) := (x^2+z^2)⁻¹
def H (t : ℝ) := (exp (2*t)-1)/2
theorem htime (t : ℝ) : HasDerivAt H (1+2*H t) t := by
  convert ((((hasDerivAt_id' t).const_mul 2).exp.sub_const 1).div_const (2:ℝ)) using 1

  unfold H
  ring
theorem qx (x z : ℝ) (hs : x^2+z^2 ≠ 0) :
    HasDerivAt (fun r => Q r z) (-2*x*(Q x z)^2) x := by
  convert ((((hasDerivAt_id' x).pow 2).add_const (z^2)).inv hs) using 1

  unfold Q
  simp only [div_eq_mul_inv,inv_pow]
  ring
theorem qz (x z : ℝ) (hs : x^2+z^2 ≠ 0) :
    HasDerivAt (fun r => Q x r) (-2*z*(Q x z)^2) z := by
  convert ((((hasDerivAt_id' z).pow 2).const_add (x^2)).inv hs) using 1

  unfold Q
  simp only [div_eq_mul_inv,inv_pow]
  ring

def U (_t x _y z : ℝ) := (x * ((1) + ((-3) * (Q x z))))
def W (_t x _y z : ℝ) := (z * ((1) + ((-3) * (Q x z))))
def V (t x y z : ℝ) := ((z^(2)) + ((-2) * y) + ((2) * (H t)) + ((-12) * ((H t)^(3)) * (((Q x z)^(2)) + ((-2) * ((Q x z)^(3)) * (z^(2))))) + ((6) * ((H t)^(2)) * ((Q x z) + ((-2) * ((Q x z)^(2)) * (z^(2))))) + ((6) * (H t) * (Q x z) * (z^(2))))
def P (_t x y z : ℝ) := ((3) + ((-2) * (y^(2))) + ((-9/2) * (Q x z)) + ((-1/2) * (x^(2))) + ((-1/2) * (z^(2))))
theorem Ux (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    HasDerivAt (fun s => (U t s y z)) ((1) + ((-3) * (Q x z)) + ((6) * ((Q x z)^(2)) * (x^(2)))) x := by
  unfold U
  convert ((hasDerivAt_id' x).mul ((hasDerivAt_const x (1)).add ((hasDerivAt_const x (-3)).mul (qx x z hs)))) using 1
  ring
theorem Uxx (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    deriv (deriv (fun s => (U t s y z))) x = (((12) * x * ((Q x z)^(2))) + ((-2) * x * ((Q x z)^(2)) * ((-3) + ((12) * (Q x z) * (x^(2)))))) := by
  have eq : deriv (fun s => (U t s y z)) =ᶠ[𝓝 x] (fun s => ((1) + ((-3) * (Q s z)) + ((6) * ((Q s z)^(2)) * (s^(2))))) := by
    have ev : ∀ᶠ s in 𝓝 x, s^2+z^2 ≠ (0:ℝ) := ((continuous_id.pow 2).add (continuous_const (y := z^2))).continuousAt.eventually_ne hs
    filter_upwards [ev] with s hne
    exact (Ux t s y z hne).deriv
  rw [eq.deriv_eq, (((hasDerivAt_const x (1)).add ((hasDerivAt_const x (-3)).mul (qx x z hs))).add (((hasDerivAt_const x (6)).mul ((qx x z hs).pow 2)).mul ((hasDerivAt_id' x).pow 2))).deriv]
  ring
theorem Uy (t x y z : ℝ) :
    HasDerivAt (fun s => (U t x s z)) (0) y := by
  unfold U
  convert (hasDerivAt_const y (x * ((1) + ((-3) * (Q x z))))) using 1
theorem Uyy (t x y z : ℝ) :
    deriv (deriv (fun s => (U t x s z))) y = (0) := by
  have eq : deriv (fun s => (U t x s z)) =ᶠ[𝓝 y] (fun _ => (0)) := by
    filter_upwards with s
    exact (Uy t x s z).deriv
  rw [eq.deriv_eq, (hasDerivAt_const y (0)).deriv]

theorem Uz (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    HasDerivAt (fun s => (U t x y s)) ((6) * x * z * ((Q x z)^(2))) z := by
  unfold U
  convert ((hasDerivAt_const z x).mul ((hasDerivAt_const z (1)).add ((hasDerivAt_const z (-3)).mul (qz x z hs)))) using 1
  ring
theorem Uzz (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    deriv (deriv (fun s => (U t x y s))) z = (((6) * x * ((Q x z)^(2))) + ((-24) * x * ((Q x z)^(3)) * (z^(2)))) := by
  have eq : deriv (fun s => (U t x y s)) =ᶠ[𝓝 z] (fun s => ((6) * x * s * ((Q x s)^(2)))) := by
    have ev : ∀ᶠ s in 𝓝 z, x^2+s^2 ≠ (0:ℝ) := ((continuous_const (y := x^2)).add (continuous_id.pow 2)).continuousAt.eventually_ne hs
    filter_upwards [ev] with s hne
    exact (Uz t x y s hne).deriv
  rw [eq.deriv_eq, ((((hasDerivAt_const z (6)).mul (hasDerivAt_const z x)).mul (hasDerivAt_id' z)).mul ((qz x z hs).pow 2)).deriv]
  ring
theorem Ut (t x y z : ℝ) :
    HasDerivAt (fun s => (U s x y z)) (0) t := by
  unfold U
  convert (hasDerivAt_const t (x * ((1) + ((-3) * (Q x z))))) using 1
theorem Wx (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    HasDerivAt (fun s => (W t s y z)) ((6) * x * z * ((Q x z)^(2))) x := by
  unfold W
  convert ((hasDerivAt_const x z).mul ((hasDerivAt_const x (1)).add ((hasDerivAt_const x (-3)).mul (qx x z hs)))) using 1
  ring
theorem Wxx (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    deriv (deriv (fun s => (W t s y z))) x = (((6) * z * ((Q x z)^(2))) + ((-24) * z * ((Q x z)^(3)) * (x^(2)))) := by
  have eq : deriv (fun s => (W t s y z)) =ᶠ[𝓝 x] (fun s => ((6) * s * z * ((Q s z)^(2)))) := by
    have ev : ∀ᶠ s in 𝓝 x, s^2+z^2 ≠ (0:ℝ) := ((continuous_id.pow 2).add (continuous_const (y := z^2))).continuousAt.eventually_ne hs
    filter_upwards [ev] with s hne
    exact (Wx t s y z hne).deriv
  rw [eq.deriv_eq, ((((hasDerivAt_const x (6)).mul (hasDerivAt_id' x)).mul (hasDerivAt_const x z)).mul ((qx x z hs).pow 2)).deriv]
  ring
theorem Wy (t x y z : ℝ) :
    HasDerivAt (fun s => (W t x s z)) (0) y := by
  unfold W
  convert (hasDerivAt_const y (z * ((1) + ((-3) * (Q x z))))) using 1
theorem Wyy (t x y z : ℝ) :
    deriv (deriv (fun s => (W t x s z))) y = (0) := by
  have eq : deriv (fun s => (W t x s z)) =ᶠ[𝓝 y] (fun _ => (0)) := by
    filter_upwards with s
    exact (Wy t x s z).deriv
  rw [eq.deriv_eq, (hasDerivAt_const y (0)).deriv]

theorem Wz (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    HasDerivAt (fun s => (W t x y s)) ((1) + ((-3) * (Q x z)) + ((6) * ((Q x z)^(2)) * (z^(2)))) z := by
  unfold W
  convert ((hasDerivAt_id' z).mul ((hasDerivAt_const z (1)).add ((hasDerivAt_const z (-3)).mul (qz x z hs)))) using 1
  ring
theorem Wzz (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    deriv (deriv (fun s => (W t x y s))) z = (((12) * z * ((Q x z)^(2))) + ((-2) * z * ((Q x z)^(2)) * ((-3) + ((12) * (Q x z) * (z^(2)))))) := by
  have eq : deriv (fun s => (W t x y s)) =ᶠ[𝓝 z] (fun s => ((1) + ((-3) * (Q x s)) + ((6) * ((Q x s)^(2)) * (s^(2))))) := by
    have ev : ∀ᶠ s in 𝓝 z, x^2+s^2 ≠ (0:ℝ) := ((continuous_const (y := x^2)).add (continuous_id.pow 2)).continuousAt.eventually_ne hs
    filter_upwards [ev] with s hne
    exact (Wz t x y s hne).deriv
  rw [eq.deriv_eq, (((hasDerivAt_const z (1)).add ((hasDerivAt_const z (-3)).mul (qz x z hs))).add (((hasDerivAt_const z (6)).mul ((qz x z hs).pow 2)).mul ((hasDerivAt_id' z).pow 2))).deriv]
  ring
theorem Wt (t x y z : ℝ) :
    HasDerivAt (fun s => (W s x y z)) (0) t := by
  unfold W
  convert (hasDerivAt_const t (z * ((1) + ((-3) * (Q x z))))) using 1
theorem Vx (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    HasDerivAt (fun s => (V t s y z)) ((-2) * x * ((Q x z)^(2)) * (((-12) * ((H t)^(3)) * (((2) * (Q x z)) + ((-6) * ((Q x z)^(2)) * (z^(2))))) + ((6) * (H t) * (z^(2))) + ((6) * ((H t)^(2)) * ((1) + ((-4) * (Q x z) * (z^(2))))))) x := by
  unfold V
  convert ((((((hasDerivAt_const x (z^(2))).add (hasDerivAt_const x ((-2) * y))).add (hasDerivAt_const x ((2) * (H t)))).add (((hasDerivAt_const x (-12)).mul (hasDerivAt_const x ((H t)^(3)))).mul (((qx x z hs).pow 2).add (((hasDerivAt_const x (-2)).mul ((qx x z hs).pow 3)).mul (hasDerivAt_const x (z^(2))))))).add (((hasDerivAt_const x (6)).mul (hasDerivAt_const x ((H t)^(2)))).mul ((qx x z hs).add (((hasDerivAt_const x (-2)).mul ((qx x z hs).pow 2)).mul (hasDerivAt_const x (z^(2))))))).add ((((hasDerivAt_const x (6)).mul (hasDerivAt_const x (H t))).mul (qx x z hs)).mul (hasDerivAt_const x (z^(2))))) using 1
  ring
theorem Vxx (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    deriv (deriv (fun s => (V t s y z))) x = (((-2) * ((Q x z)^(2)) * (((-12) * ((H t)^(3)) * (((2) * (Q x z)) + ((-6) * ((Q x z)^(2)) * (z^(2))))) + ((6) * (H t) * (z^(2))) + ((6) * ((H t)^(2)) * ((1) + ((-4) * (Q x z) * (z^(2))))))) + ((-2) * x * ((Q x z)^(2)) * (((-4) * (Q x z) * x * (((-12) * ((H t)^(3)) * (((2) * (Q x z)) + ((-6) * ((Q x z)^(2)) * (z^(2))))) + ((6) * (H t) * (z^(2))) + ((6) * ((H t)^(2)) * ((1) + ((-4) * (Q x z) * (z^(2))))))) + ((-2) * x * ((Q x z)^(2)) * (((-24) * ((H t)^(2)) * (z^(2))) + ((-12) * ((H t)^(3)) * ((2) + ((-12) * (Q x z) * (z^(2)))))))))) := by
  have eq : deriv (fun s => (V t s y z)) =ᶠ[𝓝 x] (fun s => ((-2) * s * ((Q s z)^(2)) * (((-12) * ((H t)^(3)) * (((2) * (Q s z)) + ((-6) * ((Q s z)^(2)) * (z^(2))))) + ((6) * (H t) * (z^(2))) + ((6) * ((H t)^(2)) * ((1) + ((-4) * (Q s z) * (z^(2)))))))) := by
    have ev : ∀ᶠ s in 𝓝 x, s^2+z^2 ≠ (0:ℝ) := ((continuous_id.pow 2).add (continuous_const (y := z^2))).continuousAt.eventually_ne hs
    filter_upwards [ev] with s hne
    exact (Vx t s y z hne).deriv
  rw [eq.deriv_eq, ((((hasDerivAt_const x (-2)).mul (hasDerivAt_id' x)).mul ((qx x z hs).pow 2)).mul (((((hasDerivAt_const x (-12)).mul (hasDerivAt_const x ((H t)^(3)))).mul (((hasDerivAt_const x (2)).mul (qx x z hs)).add (((hasDerivAt_const x (-6)).mul ((qx x z hs).pow 2)).mul (hasDerivAt_const x (z^(2)))))).add (hasDerivAt_const x ((6) * (H t) * (z^(2))))).add (((hasDerivAt_const x (6)).mul (hasDerivAt_const x ((H t)^(2)))).mul ((hasDerivAt_const x (1)).add (((hasDerivAt_const x (-4)).mul (qx x z hs)).mul (hasDerivAt_const x (z^(2)))))))).deriv]
  ring
theorem Vy (t x y z : ℝ) :
    HasDerivAt (fun s => (V t x s z)) (-2) y := by
  unfold V
  convert ((((((hasDerivAt_const y (z^(2))).add ((hasDerivAt_const y (-2)).mul (hasDerivAt_id' y))).add (hasDerivAt_const y ((2) * (H t)))).add (hasDerivAt_const y ((-12) * ((H t)^(3)) * (((Q x z)^(2)) + ((-2) * ((Q x z)^(3)) * (z^(2))))))).add (hasDerivAt_const y ((6) * ((H t)^(2)) * ((Q x z) + ((-2) * ((Q x z)^(2)) * (z^(2))))))).add (hasDerivAt_const y ((6) * (H t) * (Q x z) * (z^(2))))) using 1
  ring
theorem Vyy (t x y z : ℝ) :
    deriv (deriv (fun s => (V t x s z))) y = (0) := by
  have eq : deriv (fun s => (V t x s z)) =ᶠ[𝓝 y] (fun s => (-2)) := by
    filter_upwards with s
    exact (Vy t x s z).deriv
  rw [eq.deriv_eq, (hasDerivAt_const y (-2)).deriv]

theorem Vz (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    HasDerivAt (fun s => (V t x y s)) (((2) * z) + ((-24) * z * ((H t)^(2)) * ((Q x z)^(2))) + ((-2) * z * ((Q x z)^(2)) * (((-12) * ((H t)^(3)) * (((2) * (Q x z)) + ((-6) * ((Q x z)^(2)) * (z^(2))))) + ((6) * (H t) * (z^(2))) + ((6) * ((H t)^(2)) * ((1) + ((-4) * (Q x z) * (z^(2))))))) + ((12) * (H t) * (Q x z) * z) + ((48) * z * ((H t)^(3)) * ((Q x z)^(3)))) z := by
  unfold V
  convert (((((((hasDerivAt_id' z).pow 2).add (hasDerivAt_const z ((-2) * y))).add (hasDerivAt_const z ((2) * (H t)))).add (((hasDerivAt_const z (-12)).mul (hasDerivAt_const z ((H t)^(3)))).mul (((qz x z hs).pow 2).add (((hasDerivAt_const z (-2)).mul ((qz x z hs).pow 3)).mul ((hasDerivAt_id' z).pow 2))))).add (((hasDerivAt_const z (6)).mul (hasDerivAt_const z ((H t)^(2)))).mul ((qz x z hs).add (((hasDerivAt_const z (-2)).mul ((qz x z hs).pow 2)).mul ((hasDerivAt_id' z).pow 2))))).add ((((hasDerivAt_const z (6)).mul (hasDerivAt_const z (H t))).mul (qz x z hs)).mul ((hasDerivAt_id' z).pow 2))) using 1
  ring
theorem Vzz (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    deriv (deriv (fun s => (V t x y s))) z = ((2) + ((-24) * ((H t)^(2)) * ((Q x z)^(2))) + ((-2) * ((Q x z)^(2)) * (((-12) * ((H t)^(3)) * (((2) * (Q x z)) + ((-6) * ((Q x z)^(2)) * (z^(2))))) + ((6) * (H t) * (z^(2))) + ((6) * ((H t)^(2)) * ((1) + ((-4) * (Q x z) * (z^(2))))))) + ((12) * (H t) * (Q x z)) + ((48) * ((H t)^(3)) * ((Q x z)^(3))) + ((-2) * z * ((Q x z)^(2)) * (((12) * (H t) * z) + ((-48) * (Q x z) * z * ((H t)^(2))) + ((144) * z * ((H t)^(3)) * ((Q x z)^(2))))) + ((-2) * z * ((Q x z)^(2)) * (((12) * (H t) * z) + ((-48) * (Q x z) * z * ((H t)^(2))) + ((-4) * (Q x z) * z * (((-12) * ((H t)^(3)) * (((2) * (Q x z)) + ((-6) * ((Q x z)^(2)) * (z^(2))))) + ((6) * (H t) * (z^(2))) + ((6) * ((H t)^(2)) * ((1) + ((-4) * (Q x z) * (z^(2))))))) + ((-2) * z * ((Q x z)^(2)) * (((-24) * ((H t)^(2)) * (z^(2))) + ((-12) * ((H t)^(3)) * ((2) + ((-12) * (Q x z) * (z^(2))))))) + ((144) * z * ((H t)^(3)) * ((Q x z)^(2)))))) := by
  have eq : deriv (fun s => (V t x y s)) =ᶠ[𝓝 z] (fun s => (((2) * s) + ((-24) * s * ((H t)^(2)) * ((Q x s)^(2))) + ((-2) * s * ((Q x s)^(2)) * (((-12) * ((H t)^(3)) * (((2) * (Q x s)) + ((-6) * ((Q x s)^(2)) * (s^(2))))) + ((6) * (H t) * (s^(2))) + ((6) * ((H t)^(2)) * ((1) + ((-4) * (Q x s) * (s^(2))))))) + ((12) * (H t) * (Q x s) * s) + ((48) * s * ((H t)^(3)) * ((Q x s)^(3))))) := by
    have ev : ∀ᶠ s in 𝓝 z, x^2+s^2 ≠ (0:ℝ) := ((continuous_const (y := x^2)).add (continuous_id.pow 2)).continuousAt.eventually_ne hs
    filter_upwards [ev] with s hne
    exact (Vz t x y s hne).deriv
  rw [eq.deriv_eq, ((((((hasDerivAt_const z (2)).mul (hasDerivAt_id' z)).add ((((hasDerivAt_const z (-24)).mul (hasDerivAt_id' z)).mul (hasDerivAt_const z ((H t)^(2)))).mul ((qz x z hs).pow 2))).add ((((hasDerivAt_const z (-2)).mul (hasDerivAt_id' z)).mul ((qz x z hs).pow 2)).mul (((((hasDerivAt_const z (-12)).mul (hasDerivAt_const z ((H t)^(3)))).mul (((hasDerivAt_const z (2)).mul (qz x z hs)).add (((hasDerivAt_const z (-6)).mul ((qz x z hs).pow 2)).mul ((hasDerivAt_id' z).pow 2)))).add (((hasDerivAt_const z (6)).mul (hasDerivAt_const z (H t))).mul ((hasDerivAt_id' z).pow 2))).add (((hasDerivAt_const z (6)).mul (hasDerivAt_const z ((H t)^(2)))).mul ((hasDerivAt_const z (1)).add (((hasDerivAt_const z (-4)).mul (qz x z hs)).mul ((hasDerivAt_id' z).pow 2))))))).add ((((hasDerivAt_const z (12)).mul (hasDerivAt_const z (H t))).mul (qz x z hs)).mul (hasDerivAt_id' z))).add ((((hasDerivAt_const z (48)).mul (hasDerivAt_id' z)).mul (hasDerivAt_const z ((H t)^(3)))).mul ((qz x z hs).pow 3))).deriv]
  ring
theorem Vt (t x y z : ℝ) :
    HasDerivAt (fun s => (V s x y z)) (((1) + ((2) * (H t))) * ((2) + ((-36) * ((H t)^(2)) * (((Q x z)^(2)) + ((-2) * ((Q x z)^(3)) * (z^(2))))) + ((6) * (Q x z) * (z^(2))) + ((12) * (H t) * ((Q x z) + ((-2) * ((Q x z)^(2)) * (z^(2))))))) t := by
  unfold V
  convert ((((((hasDerivAt_const t (z^(2))).add (hasDerivAt_const t ((-2) * y))).add ((hasDerivAt_const t (2)).mul (htime t))).add (((hasDerivAt_const t (-12)).mul ((htime t).pow 3)).mul (hasDerivAt_const t (((Q x z)^(2)) + ((-2) * ((Q x z)^(3)) * (z^(2))))))).add (((hasDerivAt_const t (6)).mul ((htime t).pow 2)).mul (hasDerivAt_const t ((Q x z) + ((-2) * ((Q x z)^(2)) * (z^(2))))))).add ((((hasDerivAt_const t (6)).mul (htime t)).mul (hasDerivAt_const t (Q x z))).mul (hasDerivAt_const t (z^(2))))) using 1
  ring
theorem Px (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    HasDerivAt (fun s => (P t s y z)) (((-1) * x) + ((9) * x * ((Q x z)^(2)))) x := by
  unfold P
  convert (((((hasDerivAt_const x (3)).add (hasDerivAt_const x ((-2) * (y^(2))))).add ((hasDerivAt_const x (-9/2)).mul (qx x z hs))).add ((hasDerivAt_const x (-1/2)).mul ((hasDerivAt_id' x).pow 2))).add (hasDerivAt_const x ((-1/2) * (z^(2))))) using 1
  ring
theorem Py (t x y z : ℝ) :
    HasDerivAt (fun s => (P t x s z)) ((-4) * y) y := by
  unfold P
  convert (((((hasDerivAt_const y (3)).add ((hasDerivAt_const y (-2)).mul ((hasDerivAt_id' y).pow 2))).add (hasDerivAt_const y ((-9/2) * (Q x z)))).add (hasDerivAt_const y ((-1/2) * (x^(2))))).add (hasDerivAt_const y ((-1/2) * (z^(2))))) using 1
  ring
theorem Pz (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    HasDerivAt (fun s => (P t x y s)) (((-1) * z) + ((9) * z * ((Q x z)^(2)))) z := by
  unfold P
  convert (((((hasDerivAt_const z (3)).add (hasDerivAt_const z ((-2) * (y^(2))))).add ((hasDerivAt_const z (-9/2)).mul (qz x z hs))).add (hasDerivAt_const z ((-1/2) * (x^(2))))).add ((hasDerivAt_const z (-1/2)).mul ((hasDerivAt_id' z).pow 2))) using 1
  ring
theorem Pt (t x y z : ℝ) :
    HasDerivAt (fun s => (P s x y z)) (0) t := by
  unfold P
  convert (hasDerivAt_const t ((3) + ((-2) * (y^(2))) + ((-9/2) * (Q x z)) + ((-1/2) * (x^(2))) + ((-1/2) * (z^(2))))) using 1
end
end EnincaVortex.Evolution
~~~
