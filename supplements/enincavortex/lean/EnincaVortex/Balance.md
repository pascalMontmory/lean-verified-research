# Balance

[Source](Balance.lean) · [Guide](../../README.md)

~~~lean
import EnincaVortex.Evolution
import Mathlib.Tactic.LinearCombination
namespace EnincaVortex.Evolution
noncomputable section
open Real
abbrev Field := ℝ → ℝ → ℝ → ℝ → ℝ
def dx (f : Field) (t x y z : ℝ) := deriv (fun s => f t s y z) x
def dy (f : Field) (t x y z : ℝ) := deriv (fun s => f t x s z) y
def dz (f : Field) (t x y z : ℝ) := deriv (fun s => f t x y s) z
def balance (f : Field) (dp t x y z : ℝ) :=
  deriv (fun s => f s x y z) t + U t x y z * dx f t x y z +
    V t x y z * dy f t x y z + W t x y z * dz f t x y z + dp =
    dx (dx f) t x y z + dy (dy f) t x y z + dz (dz f) t x y z

theorem qid (x z : ℝ) (hs : x^2+z^2 ≠ 0) : (x^2+z^2)*Q x z = 1 := by
  exact mul_inv_cancel hs

theorem U_law (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    balance U (dx P t x y z) t x y z := by
  unfold balance dx dy dz
  rw [(Ut t x y z).deriv,
    (Ux t x y z hs).deriv,
    (Uy t x y z).deriv,
    (Uz t x y z hs).deriv,
    (Uxx t x y z hs),
    (Uyy t x y z),
    (Uzz t x y z hs),
    (Px t x y z hs).deriv]
  unfold U V W
  linear_combination (((6) * (Q x z) * x) + ((6) * x * ((Q x z)^(2)))) * qid x z hs
theorem V_law (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    balance V (dy P t x y z) t x y z := by
  unfold balance dx dy dz
  rw [(Vt t x y z).deriv,
    (Vx t x y z hs).deriv,
    (Vy t x y z).deriv,
    (Vz t x y z hs).deriv,
    (Vxx t x y z hs),
    (Vyy t x y z),
    (Vzz t x y z hs),
    (Py t x y z).deriv]
  unfold U V W
  linear_combination (((-12) * (Q x z) * ((H t)^(2))) + ((-12) * ((H t)^(2)) * ((Q x z)^(2))) + ((48) * ((H t)^(3)) * ((Q x z)^(2))) + ((144) * ((H t)^(3)) * ((Q x z)^(3))) + ((-720) * ((H t)^(3)) * ((Q x z)^(4)) * (z^(2))) + ((-144) * ((H t)^(3)) * ((Q x z)^(3)) * (z^(2))) + ((-12) * (H t) * (Q x z) * (z^(2))) + ((-12) * (H t) * ((Q x z)^(2)) * (z^(2))) + ((48) * ((H t)^(2)) * ((Q x z)^(2)) * (z^(2))) + ((144) * ((H t)^(2)) * ((Q x z)^(3)) * (z^(2)))) * qid x z hs
theorem W_law (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    balance W (dz P t x y z) t x y z := by
  unfold balance dx dy dz
  rw [(Wt t x y z).deriv,
    (Wx t x y z hs).deriv,
    (Wy t x y z).deriv,
    (Wz t x y z hs).deriv,
    (Wxx t x y z hs),
    (Wyy t x y z),
    (Wzz t x y z hs),
    (Pz t x y z hs).deriv]
  unfold U V W
  linear_combination (((6) * (Q x z) * z) + ((6) * z * ((Q x z)^(2)))) * qid x z hs
theorem div_law (t x y z : ℝ) (hs : x^2+z^2 ≠ 0) :
    dx U t x y z + dy V t x y z + dz W t x y z = 0 := by
  unfold dx dy dz
  rw [(Ux t x y z hs).deriv,
    (Vy t x y z).deriv,
    (Wz t x y z hs).deriv]
  linear_combination ((6) * (Q x z)) * qid x z hs

end
end EnincaVortex.Evolution
~~~
