import Comparison
namespace EnincaVortex.Engine
open Set Real intervalIntegral
noncomputable section

-- R maps pressure work to density. x = (r/a)^2. m/(π J^2).
def work (v x : ℝ) := v^2*(1-x/2)-50
def axialSpeed (k : ℝ → ℝ) (u v x : ℝ) := √(u^2+k x*v^2)
def integrand (R k : ℝ → ℝ) (u v x : ℝ) :=
  R (work v x) * (axialSpeed k u v x / v^2)
def rate (R k : ℝ → ℝ) (u v : ℝ) := ∫ x in (0:ℝ)..1, integrand R k u v x

variable {R k : ℝ → ℝ} {u z v w : ℝ}
structure Model (R k : ℝ → ℝ) : Prop where
  positive : ∀ d, 0 < R d
  decreasing : Antitone R
  shape : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ k x
  regular : ∀ u v, ContinuousOn (integrand R k u v) (Icc 0 1)

theorem speed_pos (m : Model R k) (hu : 0 < u) (v : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 < axialSpeed k u v x :=
  sqrt_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos hu 2)
    (mul_nonneg (m.shape x hx) (sq_nonneg v)))

theorem rate_strict (m : Model R k) (hu : 0 < u) (hv : 0 < v) (lt : v < w)
    (hz : 0 < z) (le : z ≤ u) : rate R k z w < rate R k u v := by
  have hw := hv.trans lt
  have aux : ∀ x ∈ Icc (0:ℝ) 1, integrand R k z w x < integrand R k u v x := by
    intro x hx
    have hk := m.shape x hx
    have zz : z^2 ≤ u^2 := by nlinarith only [hz,le]
    have vv : v^2 < w^2 := by nlinarith only [hv,lt]
    have r := speed_pos m hu v hx
    have cmp : axialSpeed k z w x * v < axialSpeed k u v x * w := by
      have e : (axialSpeed k z w x)^2*v^2 < (axialSpeed k u v x)^2*w^2 := by
        unfold axialSpeed
        rw [sq_sqrt (add_nonneg (sq_nonneg z) (mul_nonneg hk (sq_nonneg w))),
            sq_sqrt (add_nonneg (sq_nonneg u) (mul_nonneg hk (sq_nonneg v)))]
        linarith only [mul_le_mul_of_nonneg_right zz (sq_nonneg v),
          mul_lt_mul_of_pos_left vv (pow_pos hu 2)]
      by_contra! h
      have d := mul_self_le_mul_self (mul_pos r hw).le h
      linarith only [d,e]
    have j : axialSpeed k z w x/w^2 < axialSpeed k u v x/v^2 := by
      rw [div_lt_div_iff (pow_pos hw 2) (pow_pos hv 2)]
      linarith only [mul_lt_mul_of_pos_right cmp hv,mul_lt_mul_of_pos_left lt (mul_pos r hw)]
    have b : work v x ≤ work w x :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right vv.le (by linarith [hx.2])) _
    exact (mul_lt_mul_of_pos_left j (m.positive (work w x))).trans_le
      (mul_le_mul_of_nonneg_right (m.decreasing b) (div_pos r (pow_pos hv 2)).le)
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (m.regular z w) (m.regular u v)
  · exact fun x hx => (aux x ⟨hx.1.le,hx.2⟩).le
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,aux 0 (left_mem_Icc.mpr zero_le_one)⟩

theorem rate_rises (m : Model R k) (hv : 0 < v) (hu : 0 < u) (lt : u < z) :
    rate R k u v < rate R k z v := by
  have aux : ∀ x ∈ Icc (0:ℝ) 1, integrand R k u v x < integrand R k z v x := by
    intro x hx
    have h : u^2 < z^2 := by nlinarith only [hu,lt]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
      (sqrt_lt_sqrt (add_nonneg (sq_nonneg u) (mul_nonneg (m.shape x hx) (sq_nonneg v)))
        (add_lt_add_right h _)) (pow_pos hv 2)) (m.positive _)
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (m.regular u v) (m.regular z v)
  · exact fun x hx => (aux x ⟨hx.1.le,hx.2⟩).le
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,aux 0 (left_mem_Icc.mpr zero_le_one)⟩

theorem switch_iff (m : Model R k) (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) (hw : 0 < w)
    (same : rate R k u v = rate R k z w) : (u < z ↔ v < w) ∧ (u = z ↔ v = w) := by
  have a : u < z ↔ v < w := by
    constructor
    · intro l
      by_contra! e
      rcases e.eq_or_lt with r|r
      · subst w
        exact (rate_rises m hv hu l).ne same
      · exact (rate_strict m hz hw r hu l.le).ne same
    · intro l
      by_contra! e
      exact (rate_strict m hu hv l hz e).ne same.symm
  refine ⟨a,?_⟩
  constructor
  · rintro rfl
    exact le_antisymm (le_of_not_gt (fun h => (rate_strict m hu hw h hu le_rfl).ne same))
      (le_of_not_gt (fun h => (rate_strict m hu hv h hu le_rfl).ne same.symm))
  · rintro rfl
    exact le_antisymm (le_of_not_gt (fun h => (rate_rises m hv hz h).ne same.symm))
      (le_of_not_gt (fun h => (rate_rises m hv hu h).ne same))

theorem unique_switch (m : Model R k) (hv : 0 < v) {a b M : ℝ}
    (ha : 0 < a) (ab : a < b) (c : ContinuousOn (fun s => rate R k s v) (Icc a b))
    (lo : rate R k a v < M) (hi : M < rate R k b v) :
    ∃! s, 0 < s ∧ rate R k s v = M := by
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc ab.le c
    (show M ∈ Icc (rate R k a v) (rate R k b v) from ⟨lo.le,hi.le⟩)
  have p := ha.trans_le hs.1
  refine ⟨s,⟨p,e⟩,?_⟩
  intro t ht
  exact (switch_iff m ht.1 hv p hv (ht.2.trans e.symm)).2.mpr rfl
end
end EnincaVortex.Engine
