# Torque

[Source](Torque.lean) · [Guide](../../README.md)

~~~lean
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- See the supplement guide for assumptions and scope.
namespace EnincaVortex.Torque
open Set Real
noncomputable section
def L (x y u v : ℝ → ℝ) (t : ℝ) := x t * v t - y t * u t

theorem witness (x y u v A B : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, HasDerivAt x (u t) t ∧ HasDerivAt y (v t) t ∧
      HasDerivAt u (A t) t ∧ HasDerivAt v (B t) t) :
    ∃ c ∈ Ioo a b, L x y u v b - L x y u v a = (x c * B c - y c * A c) * (b-a) := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (L x y u v) (x t * B t - y t * A t) t := by
    intro t ht
    obtain ⟨hx,hy,hu,hv⟩ := h t ht
    convert (hx.mul hv).sub (hy.mul hu) using 1
    ring
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (L x y u v)
    (fun t => x t * B t - y t * A t) hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  exact ⟨c,hc,((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

theorem bound (x y u v A B : ℝ → ℝ) {a b M : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, HasDerivAt x (u t) t ∧ HasDerivAt y (v t) t ∧
      HasDerivAt u (A t) t ∧ HasDerivAt v (B t) t)
    (hm : ∀ t ∈ Ioo a b, |x t * B t - y t * A t| ≤ M) :
    |L x y u v b - L x y u v a| ≤ M * (b-a) := by
  obtain ⟨c,hc,e⟩ := witness x y u v A B hab h
  rw [e, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right (hm c hc) (sub_pos.mpr hab).le

def vel (k t q : ℝ) := k*t*q
def press (k t q : ℝ) := -(k+k^2*t^2)*q^2/2
def pos (k q t : ℝ) := q * exp (k*t^2/2)

theorem euler (k t q : ℝ) :
    deriv (fun s => vel k s q) t + vel k t q * deriv (vel k t) q =
      -deriv (press k t) q := by
  have ht := ((hasDerivAt_id' t).const_mul k).mul_const q
  have hq := (hasDerivAt_id' q).const_mul (k*t)
  have hp := (((hasDerivAt_id' q).pow 2).const_mul (-(k+k^2*t^2))).div_const (2:ℝ)
  unfold vel press
  rw [ht.deriv,hq.deriv,hp.deriv]
  ring

theorem path (k q t : ℝ) :
    HasDerivAt (pos k q) (vel k t (pos k q t)) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_mul k).div_const (2:ℝ)
  convert h.exp.const_mul q using 1
  unfold pos vel
  ring

theorem divergence (t x y z : ℝ) :
    deriv (vel (-1) t) x + deriv (vel (-2) t) y + deriv (vel 3 t) z = 0 := by
  have h (k q : ℝ) : deriv (vel k t) q = k*t := by
    simpa [vel] using ((hasDerivAt_id' q).const_mul (k*t)).deriv
  rw [h,h,h]
  ring

theorem curl_component (k j t x y : ℝ) :
    deriv (fun _ : ℝ => vel k t x) y - deriv (fun _ : ℝ => vel j t y) x = 0 := by
  simp

theorem initial (k q : ℝ) : pos k q 0 = q ∧ vel k 0 q = 0 ∧ vel k q 0 = 0 := by
  simp [pos,vel]

theorem inflow (t x y : ℝ) (ht : 0 < t) (h : 0 < x^2+y^2) :
    x * vel (-1) t x + y * vel (-2) t y < 0 := by
  unfold vel
  nlinarith [mul_pos ht (show 0 < x^2+2*y^2 by nlinarith [sq_nonneg y])]

theorem nonzero (t x y : ℝ) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    L (pos (-1) x) (pos (-2) y)
      (fun s => vel (-1) s (pos (-1) x s)) (fun s => vel (-2) s (pos (-2) y s)) t < 0 := by
  have hp : 0 < t * pos (-1) x t * pos (-2) y t :=
    mul_pos (mul_pos ht (mul_pos hx (Real.exp_pos _))) (mul_pos hy (Real.exp_pos _))
  unfold L vel
  dsimp only
  nlinarith only [hp]

theorem outflow (t H : ℝ) (ht : 0 < t) (hH : 0 < H) : 0 < vel 3 t H :=
  mul_pos (mul_pos (by linarith) ht) hH

theorem torque (t x y : ℝ) :
    x * (-deriv (press (-2) t) y) - y * (-deriv (press (-1) t) x) =
    (3*t^2-1)*x*y := by
  have h (k q : ℝ) : deriv (press k t) q = -(k+k^2*t^2)*q := by
    unfold press
    rw [((((hasDerivAt_id' q).pow 2).const_mul (-(k+k^2*t^2))).div_const (2:ℝ)).deriv]
    ring
  rw [h,h]
  ring

-- Along a curve at fixed physical time the velocity one-form is exact.
theorem potential (t s : ℝ) (x y z : ℝ → ℝ) (u v w : ℝ)
    (hx : HasDerivAt x u s) (hy : HasDerivAt y v s) (hz : HasDerivAt z w s) :
    HasDerivAt (fun r => t * (-(x r)^2 - 2*(y r)^2 + 3*(z r)^2)/2)
      (vel (-1) t (x s)*u + vel (-2) t (y s)*v + vel 3 t (z s)*w) s := by
  have h := (((hx.pow 2).neg.sub ((hy.pow 2).const_mul 2)).add ((hz.pow 2).const_mul 3))
  convert (h.const_mul t).div_const 2 using 1
  unfold vel
  ring

end
end EnincaVortex.Torque
~~~
