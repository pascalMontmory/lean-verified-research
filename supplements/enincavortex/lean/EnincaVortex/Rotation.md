# Rotation

[Source](Rotation.lean) · [Guide](../../README.md)

~~~lean
import EnincaVortex.Saturation
import Mathlib.Tactic.NormNum

namespace EnincaVortex.Saturation
open Set Real
noncomputable section
namespace Parcel
variable (P : Parcel)

def factor (h q : ℝ) := (P.eps+(P.w-q))*(P.T+h*q)
def alpha (Rv h q : ℝ) := Rv*P.factor h q/(P.p*(1+P.w))

theorem positive {h q : ℝ} (hh : 0 ≤ h) (e : P.Equil h q) : 0 < P.factor h q :=
  mul_pos (add_pos_of_pos_of_nonneg P.he (sub_nonneg.mpr e.1.2))
    (add_pos_of_pos_of_nonneg P.ht (mul_nonneg hh e.1.1))

theorem expansion {h a b : ℝ} (hh : 0 < h) (wet : P.sat P.T < P.vap P.w)
    (cold : P.Equil 0 a) (warm : P.Equil h b) : P.factor 0 a < P.factor h b := by
  obtain ⟨_,l,t⟩ := P.feedback hh wet cold warm
  unfold factor
  rw [zero_mul,add_zero]
  have e := add_pos_of_pos_of_nonneg P.he (sub_nonneg.mpr cold.1.2)
  exact mul_lt_mul_of_pos_of_pos (by linarith) t e (P.ht.trans t)

theorem volume {h a b Rv : ℝ} (hr : 0 < Rv) (hh : 0 < h)
    (wet : P.sat P.T < P.vap P.w) (cold : P.Equil 0 a) (warm : P.Equil h b) :
    P.alpha Rv 0 a < P.alpha Rv h b := by
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (P.expansion hh wet cold warm) hr)
    (mul_pos P.hp (by linarith [P.hw]))

theorem ratio {h a b Rv r g₀ g₁ u v : ℝ} (hc : 0 < Rv) (hr : 0 < r)
    (hg : 0 < g₀) (cold : P.Equil 0 a)
    (e₀ : u^2 = r*P.alpha Rv 0 a*g₀) (e₁ : v^2 = r*P.alpha Rv h b*g₁) :
    v^2/u^2 = g₁/g₀*(P.factor h b/P.factor 0 a) := by
  have hp := P.hp
  have hw : 0 < 1+P.w := by linarith [P.hw]
  have hf := P.positive (le_refl 0) cold
  rw [e₀,e₁]
  unfold alpha
  field_simp [hc.ne',hr.ne',hg.ne',hp.ne',hw.ne',hf.ne']
  ring

theorem faster {h a b Rv r g₀ g₁ u v : ℝ} (hc : 0 < Rv) (hr : 0 < r)
    (hg : 0 < g₀) (hh : 0 < h) (warm : P.Equil h b)
    (e₀ : u^2 = r*P.alpha Rv 0 a*g₀) (e₁ : v^2 = r*P.alpha Rv h b*g₁) :
    |u| < |v| ↔ P.factor 0 a/P.factor h b < g₁/g₀ := by
  have hf := P.positive hh.le warm
  have scale : 0 < r*Rv/(P.p*(1+P.w)) :=
    div_pos (mul_pos hr hc) (mul_pos P.hp (by linarith [P.hw]))
  rw [← sq_lt_sq,e₀,e₁,div_lt_div_iff hf hg]
  unfold alpha
  conv_rhs => rw [← mul_lt_mul_left scale]
  simp only [div_eq_mul_inv]
  constructor <;> intro k <;> linarith only [k]

theorem same_gradient {h a b Rv r g u v : ℝ} (hc : 0 < Rv) (hr : 0 < r)
    (hg : 0 < g) (hh : 0 < h) (wet : P.sat P.T < P.vap P.w)
    (cold : P.Equil 0 a) (warm : P.Equil h b)
    (e₀ : u^2 = r*P.alpha Rv 0 a*g) (e₁ : v^2 = r*P.alpha Rv h b*g) :
    |u| < |v| := by
  rw [← sq_lt_sq,e₀,e₁]
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (P.volume hc hh wet cold warm) hr) hg

theorem fixed_momentum (r u v : ℝ) (hr : 0 < r) (same : r*u=r*v) : u=v :=
  mul_left_cancel₀ hr.ne' same

end Parcel
end
end EnincaVortex.Saturation
~~~
