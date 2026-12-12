import Bound
namespace EnincaVortex.Engine
open Set intervalIntegral

theorem robust_weight {v w u z t s k g : ℝ} (hv : 0 < v) (hw : v ≤ w)
    (_hu : 0 < u) (hz : 0 ≤ z) (hk : 0 ≤ k) (ht : 0 < t) (_hs : 0 ≤ s)
    (supply : z ≤ g*u) (one : t^2 = u^2 + k*v^2) (two : s^2 = z^2 + k*w^2)
    (hg : 1 ≤ g) : s/w^2 ≤ g * (t/v^2) := by
  have gp : 0 < g := lt_of_lt_of_le zero_lt_one hg
  have pw := hv.trans_le hw
  have vv : v^2 ≤ w^2 := by nlinarith only [hv,hw]
  have zz : z^2 ≤ (g*u)^2 := by nlinarith only [hz,supply]
  have e : s^2*v^2 ≤ (g*t)^2*w^2 := by
    rw [two,mul_pow,one]
    have m := mul_le_mul zz vv (sq_nonneg v) (sq_nonneg (g*u))
    have n := mul_le_mul_of_nonneg_right (show 1 ≤ g^2 by nlinarith only [hg])
      (mul_nonneg (mul_nonneg hk (sq_nonneg v)) (sq_nonneg w))
    linarith only [m,n]
  have l : s*v ≤ g*t*w := by
    by_contra! h
    have r := mul_self_lt_mul_self (mul_nonneg (mul_pos gp ht).le pw.le) h
    linarith only [e,r]
  rw [← mul_div_assoc,div_le_div_iff (pow_pos pw 2) (pow_pos hv 2)]
  linarith only [mul_le_mul l hw hv.le (mul_nonneg (mul_pos gp ht).le pw.le)]
theorem robust_speed {v w u z g : ℝ} {k t s ρ σ : ℝ → ℝ}
    (hv : 0 < v) (hu : 0 < u) (hz : 0 ≤ z) (supply : z ≤ g*u)
    (hg : 1 ≤ g)
    (law : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ k x ∧ 0 < t x ∧ 0 ≤ s x ∧
      (t x)^2 = u^2 + k x*v^2 ∧ (s x)^2 = z^2 + k x*w^2)
    (density : v ≤ w → ∀ x ∈ Icc (0:ℝ) 1, 0 < σ x ∧ g * σ x < ρ x)
    (c : ContinuousOn (fun x => σ x * (s x/w^2)) (Icc 0 1))
    (d : ContinuousOn (fun x => ρ x * (t x/v^2)) (Icc 0 1))
    (mass : (∫ x in (0:ℝ)..1, ρ x * (t x/v^2)) = ∫ x in (0:ℝ)..1, σ x * (s x/w^2)) :
    w < v := by
  by_contra! h
  have aux : ∀ x ∈ Icc (0:ℝ) 1, σ x * (s x/w^2) < ρ x * (t x/v^2) := by
    intro x hx
    obtain ⟨hk,ht,hs,e,f⟩ := law x hx
    obtain ⟨hp,hl⟩ := density h x hx
    have cmp := robust_weight hv h hu hz hk ht hs supply e f hg
    have lhs := mul_le_mul_of_nonneg_left cmp hp.le
    have rhs := mul_lt_mul_of_pos_right hl (div_pos ht (pow_pos hv 2))
    linarith only [lhs,rhs]
  apply mass.not_gt
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one c d
  · exact fun x hx => (aux x ⟨hx.1.le,hx.2⟩).le
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,aux 0 (left_mem_Icc.mpr zero_le_one)⟩

theorem pressure_floor {v w b x C D : ℝ} (hv : 0 < v) (hb : 0 < b)
    (test : b*v ≤ w) (hx : x ∈ Icc (0:ℝ) 1)
    (ref : C+50 = v^2*(1-x/2)) (hot : D+50 = w^2*(1-x/2)) :
    b^2*(C+50)-50 ≤ D := by
  have sq : (b*v)^2 ≤ w^2 := by nlinarith only [test,mul_pos hb hv]
  have e := mul_le_mul_of_nonneg_right sq (show 0 ≤ 1-x/2 by linarith [hx.2])
  rw [ref]
  linarith only [e,hot]

theorem margins : (997761:ℝ)/1000000 < (999/1000 : ℝ)^2 ∧
    (1002/1000 : ℝ)*(997761/1000000) < 1 := by norm_num
end EnincaVortex.Engine
