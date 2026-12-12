import Switch
namespace EnincaVortex.Engine
open Set Real intervalIntegral
noncomputable section

-- In the core the specific angular momentum is J*x. Outside it is J.
theorem momentum_core {a r : ℝ} (J : ℝ) (hr : r ≤ a) :
    r * speed J a r = J * (r/a)^2 := by
  rw [speed,if_pos hr]
  ring

theorem momentum_outer {a r : ℝ} (J : ℝ) (ha : 0 < a) (hr : a ≤ r) :
    r * speed J a r = J := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [momentum_core J le_rfl,div_self ha.ne',one_pow,mul_one]
  rw [speed,if_neg h.not_le,mul_div_cancel₀ _ (ha.trans h).ne']

-- All mass terms divided by π J². Angular momentum flux divided by π J³.
def deficit (R k : ℝ → ℝ) (u v : ℝ) :=
  ∫ x in (0:ℝ)..1, (1-x)*integrand R k u v x
def angular (R k : ℝ → ℝ) (u v outside : ℝ) :=
  outside + ∫ x in (0:ℝ)..1, x*integrand R k u v x

variable {R k : ℝ → ℝ} {u z v w : ℝ}

theorem transport_identity (outside : ℝ) (c : ContinuousOn (integrand R k u v) (Icc 0 1)) :
    outside + rate R k u v - angular R k u v outside = deficit R k u v := by
  have i := c.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
  have j := ((show ContinuousOn (fun x : ℝ => x) (Icc 0 1) from continuousOn_id).mul c).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) zero_le_one
  unfold angular rate deficit
  rw [add_sub_add_left_eq_sub,← integral_sub i j]
  apply integral_congr
  intro x _
  ring

theorem transport_equiv {S l : ℝ → ℝ} {A B : ℝ}
    (c : ContinuousOn (integrand R k u v) (Icc 0 1))
    (d : ContinuousOn (integrand S l z w) (Icc 0 1))
    (total : A + rate R k u v = B + rate S l z w) :
    angular R k u v A = angular S l z w B ↔ deficit R k u v = deficit S l z w := by
  rw [← transport_identity A c,← transport_identity B d,total,sub_right_inj]

theorem weighted_strict {f g : ℝ → ℝ} (c : ContinuousOn f (Icc 0 1))
    (d : ContinuousOn g (Icc 0 1)) (cmp : ∀ x ∈ Icc (0:ℝ) 1, f x < g x) :
    (∫ x in (0:ℝ)..1, (1-x)*f x) < ∫ x in (0:ℝ)..1, (1-x)*g x := by
  have hc : ContinuousOn (fun x : ℝ => 1-x) (Icc 0 1) :=
    continuousOn_const.sub continuousOn_id
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one (hc.mul c) (hc.mul d)
  · intro x hx
    exact mul_le_mul_of_nonneg_left (cmp x ⟨hx.1.le,hx.2⟩).le (sub_nonneg.mpr hx.2)
  · refine ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩
    simpa using cmp 0 (left_mem_Icc.mpr zero_le_one)

theorem deficit_rises (m : Model R k) (hv : 0 < v) (hu : 0 < u) (lt : u < z) :
    deficit R k u v < deficit R k z v := by
  apply weighted_strict (m.regular u v) (m.regular z v)
  intro x hx
  have h : u^2 < z^2 := by nlinarith only [hu,lt]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
    (sqrt_lt_sqrt (add_nonneg (sq_nonneg u) (mul_nonneg (m.shape x hx) (sq_nonneg v)))
      (add_lt_add_right h _)) (pow_pos hv 2)) (m.positive _)

end
end EnincaVortex.Engine

namespace EnincaVortex.Engine
open Set
variable {R k : ℝ → ℝ} {u z v : ℝ}

theorem disk_rises (m : Model R k) (hv : 0 < v) (hu : 0 < u) (lt : u < z)
    {A : ℝ} (nonneg : 0 ≤ A) : u*A + rate R k u v < z*A + rate R k z v :=
  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right lt.le nonneg) (rate_rises m hv hu lt)

theorem low_test {M D A : ℝ} (m : Model R k) (hv : 0 < v) (hu : 0 < u) (hz : 0 < z)
    (a : 0 ≤ A) (mass : z*A + rate R k z v = M)
    (test : u*A + rate R k u v < M) (gap : D < deficit R k u v) :
    D < deficit R k z v := by
  have e : u < z := by
    by_contra! h
    rcases h.eq_or_lt with h|h
    · subst z
      exact test.ne mass
    · linarith only [mass,test,disk_rises m hv hz h a]
  exact gap.trans (deficit_rises m hv hu e)

theorem high_test {M D A : ℝ} (m : Model R k) (hv : 0 < v) (hu : 0 < u) (hz : 0 < z)
    (a : 0 ≤ A) (mass : z*A + rate R k z v = M)
    (test : M < u*A + rate R k u v) (gap : deficit R k u v < D) :
    deficit R k z v < D := by
  have e : z < u := by
    by_contra! h
    rcases h.eq_or_lt with h|h
    · subst z
      exact test.ne mass.symm
    · linarith only [mass,test,disk_rises m hv hu h a]
  exact (deficit_rises m hv hz e).trans gap

theorem outer_increasing {r s : ℝ} (hr : 0 < r) (hs : r ≤ s)
    (f : ℝ → ℝ) (c : Continuous f) (pos : ∀ x, 0 < f x) :
    head f 1 (100/r^2) ≤ head f 1 (100/s^2) := by
  have l : r^2 ≤ s^2 := by nlinarith only [hr,hs]
  exact (falls c pos 1).antitone (div_le_div_of_nonneg_left (by norm_num) (pow_pos hr 2) l)
end EnincaVortex.Engine
