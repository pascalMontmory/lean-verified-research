import Comparison
namespace EnincaVortex.Stretch
open Real
noncomputable section

def spin (k o t : ℝ) := o * exp (2*k*t)
def u (k w x y : ℝ) := -k*x-w*y
def v (k w x y : ℝ) := w*x-k*y
def axial (k z : ℝ) := 2*k*z
-- Pressure per unit density, up to a time-dependent constant.
def press (k w x y z : ℝ) := (w^2-k^2)/2*(x^2+y^2)-2*k^2*z^2

theorem spin_rate (k o t : ℝ) :
    HasDerivAt (spin k o) (2*k*spin k o t) t := by
  convert (((hasDerivAt_id' t).const_mul (2*k)).exp.const_mul o) using 1
  unfold spin
  ring

theorem gradient (k w x y z : ℝ) :
    deriv (fun l => press k w l y z) x = (w^2-k^2)*x ∧
    deriv (fun l => press k w x l z) y = (w^2-k^2)*y ∧
    deriv (press k w x y) z = -(4*k^2*z) := by
  have a := (((((hasDerivAt_id' x).pow 2).add_const (y^2)).const_mul
    ((w^2-k^2)/2)).sub_const (2*k^2*z^2))
  have b := (((((hasDerivAt_id' y).pow 2).const_add (x^2)).const_mul
    ((w^2-k^2)/2)).sub_const (2*k^2*z^2))
  have c := ((((hasDerivAt_id' z).pow 2).const_mul (2*k^2)).const_sub
    ((w^2-k^2)/2*(x^2+y^2)))
  unfold press
  exact ⟨a.deriv.trans (by ring),b.deriv.trans (by ring),c.deriv.trans (by ring)⟩

theorem continuity_curl (k w x y z : ℝ) :
    deriv (fun l => u k w l y) x + deriv (v k w x) y + deriv (axial k) z = 0 ∧
    deriv (fun l => v k w l y) x - deriv (u k w x) y = 2*w := by
  have a := (((hasDerivAt_id' x).const_mul (-k)).sub_const (w*y)).deriv
  have b := (((hasDerivAt_id' y).const_mul k).const_sub (w*x)).deriv
  have c := ((hasDerivAt_id' z).const_mul (2*k)).deriv
  have d := (((hasDerivAt_id' x).const_mul w).sub_const (k*y)).deriv
  have e := (((hasDerivAt_id' y).const_mul w).const_sub (-k*x)).deriv
  unfold u v axial
  rw [a,b,c,d,e]
  constructor <;> ring

-- Along any path whose instantaneous tangent is the local velocity.
theorem euler (k o t : ℝ) (X Y Z : ℝ → ℝ)
    (dx : HasDerivAt X (u k (spin k o t) (X t) (Y t)) t)
    (dy : HasDerivAt Y (v k (spin k o t) (X t) (Y t)) t)
    (dz : HasDerivAt Z (axial k (Z t)) t) :
    HasDerivAt (fun s => u k (spin k o s) (X s) (Y s))
      (-deriv (fun l => press k (spin k o t) l (Y t) (Z t)) (X t)) t ∧
    HasDerivAt (fun s => v k (spin k o s) (X s) (Y s))
      (-deriv (fun l => press k (spin k o t) (X t) l (Z t)) (Y t)) t ∧
    HasDerivAt (fun s => axial k (Z s))
      (-deriv (press k (spin k o t) (X t) (Y t)) (Z t)) t := by
  obtain ⟨a,b,c⟩ := gradient k (spin k o t) (X t) (Y t) (Z t)
  rw [a,b,c]
  have dw := spin_rate k o t
  refine ⟨?_,?_,?_⟩
  · convert (dx.const_mul (-k)).sub (dw.mul dy) using 1
    unfold u v
    ring
  · convert (dw.mul dx).sub (dy.const_mul k) using 1
    unfold u v
    ring
  · convert dz.const_mul (2*k) using 1
    unfold axial
    ring

theorem growth {k o : ℝ} (hk : 0 < k) (ho : 0 < o) :
    StrictMono (fun t => 2 * spin k o t) := by
  intro t s h
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
    (exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (mul_pos (by norm_num) hk))) ho) (by norm_num)

theorem no_seed (k t : ℝ) : spin k 0 t = 0 := by simp [spin]
end
end EnincaVortex.Stretch
