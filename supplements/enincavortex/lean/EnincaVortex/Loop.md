# Loop

[Source](Loop.lean) · [Guide](../../README.md)

~~~lean
import EnincaVortex.Balance
namespace EnincaVortex.Evolution
noncomputable section
open Real

theorem slip (t x y : ℝ) (hx : 2 ≤ x) :
    W t x y 0 = 0 ∧ dz U t x y 0 = 0 ∧ dz V t x y 0 = 0 := by
  have hs : x^2+(0:ℝ)^2 ≠ 0 := by nlinarith
  unfold dz
  rw [(Uz t x y 0 hs).deriv,(Vz t x y 0 hs).deriv]
  simp [W]

theorem flow (t x y z : ℝ) (hx : 2 ≤ x) (hz : 0 < z) :
    0 < U t x y z ∧ 0 < W t x y z := by
  have hs : 3 < x^2+z^2 := by nlinarith [sq_nonneg z]
  have hq : 0 < 1 + (-3)*Q x z := by
    have e := (mul_lt_mul_of_pos_right hs (inv_pos.mpr (show 0 < x^2+z^2 by linarith)))
    rw [mul_inv_cancel (by linarith : x^2+z^2 ≠ 0)] at e
    unfold Q
    linarith
  exact ⟨mul_pos (by linarith : 0 < x) hq,mul_pos hz hq⟩

theorem initial_vertical (x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    dx V 0 x y z - dy U 0 x y z = 0 := by
  unfold dx dy
  rw [(Vx 0 x y z hs).deriv,(Uy 0 x y z).deriv]
  simp [H]

def circulation (t : ℝ) :=
  (∫ x in (2:ℝ)..3, U t x (-1) 1 - U t x 1 1) +
  (∫ y in (-1:ℝ)..1, V t 3 y 1 - V t 2 y 1)

theorem formula (t : ℝ) :
    circulation t = 6*H t*(2*H t-5)*(4*H t+5)/125 := by
  let c := 3*H t*(2*H t-5)*(4*H t+5)/125
  have e : (fun y => V t 3 y 1 - V t 2 y 1) = fun _ : ℝ => c := by
    funext y
    dsimp only [V,Q,c]
    norm_num
    ring
  unfold circulation
  rw [e,intervalIntegral.integral_const]
  simp only [U,sub_self,intervalIntegral.integral_zero,zero_add,smul_eq_mul]
  dsimp only [c]
  ring

theorem initial : circulation 0 = 0 := by simp [formula,H]

theorem reversal : circulation (log 6 / 2) = 0 := by
  rw [formula]
  have he : H (log 6 / 2) = 5/2 := by
    unfold H
    rw [show 2*(log 6/2) = log 6 by ring,exp_log (by norm_num : (0:ℝ)<6)]
    norm_num
  rw [he]
  norm_num

theorem sustained (t : ℝ) (ht : 0 < t) (he : t < log 6 / 2) : circulation t < 0 := by
  have h1 : 0 < H t := by
    unfold H
    linarith [Real.one_lt_exp_iff.mpr (show 0 < 2*t by linarith)]
  have h2 : 2*H t-5 < 0 := by
    have e := exp_lt_exp.mpr (show 2*t < log 6 by linarith)
    rw [exp_log (by norm_num : (0:ℝ)<6)] at e
    unfold H
    linarith
  rw [formula]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by norm_num) h1) h2) (by linarith)) (by norm_num)

theorem opposite (t : ℝ) (he : log 6 / 2 < t) : 0 < circulation t := by
  have h2 : 0 < 2*H t-5 := by
    have e := exp_lt_exp.mpr (show log 6 < 2*t by linarith)
    rw [exp_log (by norm_num : (0:ℝ)<6)] at e
    unfold H
    linarith
  rw [formula]
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) h2)
    (by linarith)) (by norm_num)

def omega (t x y z : ℝ) := dx V t x y z - dy U t x y z

theorem vertical_rate (x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    HasDerivAt (fun t => omega t x y z) (-12*x*Q x z^2*z^2) 0 := by
  let a := 2*Q x z + -6*Q x z^2*z^2
  let b := 1 + -4*Q x z*z^2
  have d := htime 0
  have d1 := ((d.pow 3).const_mul (-12)).mul_const a
  have d2 := (d.const_mul 6).mul_const (z^2)
  have d3 := ((d.pow 2).const_mul 6).mul_const b
  have e : (fun t => omega t x y z) = fun t =>
      -2*x*Q x z^2 * (-12*H t^3*a + 6*H t*z^2 + 6*H t^2*b) := by
    funext t
    unfold omega dx dy
    rw [(Vx t x y z hs).deriv,(Uy t x y z).deriv,sub_zero]
  rw [e]
  convert (((d1.add d2).add d3).const_mul (-2*x*Q x z^2)) using 1
  rw [show H 0 = 0 by simp [H]]
  ring

theorem tilt (x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    (dy W 0 x y z - dz V 0 x y z) * dx W 0 x y z +
    (dz U 0 x y z - dx W 0 x y z) * dy W 0 x y z =
    deriv (fun t => omega t x y z) 0 := by
  rw [(vertical_rate x y z hs).deriv]
  unfold dx dy dz
  rw [(Wy 0 x y z).deriv,(Vz 0 x y z hs).deriv,(Wx 0 x y z hs).deriv,
      (Uz 0 x y z hs).deriv,show H 0 = 0 by simp [H]]
  ring

theorem rate_negative (x y z : ℝ) (hx : 2 ≤ x) (hz : 0 < z) :
    deriv (fun t => omega t x y z) 0 < 0 := by
  have hs : 0 < x^2+z^2 := by nlinarith
  rw [(vertical_rate x y z hs.ne').deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith)
    (pow_pos (inv_pos.mpr hs) 2)) (pow_pos hz 2)

theorem loop_rate : HasDerivAt circulation (-6/5) 0 := by
  rw [show circulation = _ from funext formula]
  have d := htime 0
  convert ((((d.const_mul 6).mul ((d.const_mul 2).sub_const 5)).mul
    ((d.const_mul 4).add_const 5)).div_const (125:ℝ)) using 1
  rw [show H 0 = 0 by simp [H]]
  norm_num
end
end EnincaVortex.Evolution
~~~
