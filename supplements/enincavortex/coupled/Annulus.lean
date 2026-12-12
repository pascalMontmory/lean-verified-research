import Coupling
namespace EnincaVortex.Engine
open Set Real intervalIntegral

theorem annulus_work {α p : ℝ → ℝ} {a r J B H : ℝ}
    (f : Flow α p J a B H) (c : Continuous α) (ha : a ≤ r) (hb : r < B) :
    head α H (p r) = ((J/r)^2 - (J/B)^2)/2 := by
  have hr := f.core_pos.trans_le ha
  have hp := hr.trans hb
  have sub : Icc r B ⊆ Icc 0 B := Icc_subset_Icc hr.le le_rfl
  have e := uIcc_of_le hb.le
  have d : ∀ t ∈ uIcc r B, HasDerivAt p (deriv p t) t :=
    fun t ht => (f.reg t (sub (e ▸ ht))).hasDerivAt
  have h := integral_comp_mul_deriv d (e.symm ▸ (f.slope.mono sub)) c
  rw [f.boundary] at h
  have same : ∀ t ∈ uIcc r B, (α ∘ p) t * deriv p t = load J r t := by
    intro t ht
    rw [e] at ht
    rw [Function.comp_apply,f.balance t (sub ht)]
    have aux : ∀ b : ℝ, 0 < b → b ≤ t → load J b t = outer J t := by
      intro b pb bt
      rcases bt.eq_or_lt with l|l
      · subst b
        rw [load,if_pos le_rfl,join J t pb]
      exact if_neg l.not_le
    exact (aux a f.core_pos (ha.trans ht.1)).trans (aux r hr ht.1).symm
  unfold head
  rw [← h,integral_congr same,outer_head J r B hr hb]
  field_simp [hr.ne',hp.ne']
  ring

theorem outer_scaled {r J B : ℝ} (hr : 0 < r) (hb : 0 < B) (edge : J/B = 10) :
    ((J/r)^2 - (J/B)^2)/2 = 50*(1/(r/B)^2-1) := by
  have e := (div_eq_iff hb.ne').mp edge
  rw [edge,e]
  field_simp [hr.ne',hb.ne']
  ring

theorem work_decreases {s t : ℝ} (hs : 0 < s) (h : s < t) :
    50*(1/t-1) < 50*(1/s-1) := by
  linarith only [one_div_lt_one_div_of_lt hs h]

theorem normalized_shift {M D L e : ℝ} (defn : M - L = D) :
    M - (1+e)*L = D - e*(M-D) := by
  rw [← defn]
  ring
end EnincaVortex.Engine
