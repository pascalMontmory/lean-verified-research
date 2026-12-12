import Comparison
namespace EnincaVortex.Engine
open Set intervalIntegral

theorem scaled_weight {v w u z t s k b : ℝ} (hv : 0 < v) (hw : b*v ≤ w)
    (hu : 0 < u) (hz : 0 ≤ z) (hk : 0 ≤ k) (ht : 0 < t) (hs : 0 ≤ s)
    (supply : z ≤ u) (one : t^2 = u^2 + k*v^2) (two : s^2 = z^2 + k*w^2)
    (hb : 0 < b) (le : b ≤ 1) :
    b^2 * (s/w^2) ≤ t/v^2 := by
  rcases le_total v w with h|h
  · have cmp := weight hv h hu hz hk ht.le hs supply one two
    exact (mul_le_of_le_one_left (div_nonneg hs (sq_nonneg w))
      (show b^2 ≤ 1 by nlinarith only [hb,le])).trans cmp
  have pw := (mul_pos hb hv).trans_le hw
  have e : w^2 ≤ v^2 := by nlinarith only [pw,h]
  have zle : z^2 ≤ u^2 := by nlinarith only [hz,supply]
  have cmp : s ≤ t := by
    have d : s^2 ≤ t^2 := by
      rw [one,two]
      exact add_le_add zle (mul_le_mul_of_nonneg_left e hk)
    nlinarith only [d,ht]
  have f : (b*v)^2 ≤ w^2 := by nlinarith only [hw,mul_pos hb hv]
  rw [← mul_div_assoc,div_le_div_iff (pow_pos pw 2) (pow_pos hv 2)]
  linarith only [mul_le_mul cmp f (sq_nonneg (b*v)) ht.le]

theorem speed_bound {v w u z b : ℝ} {k t s ρ σ : ℝ → ℝ}
    (hv : 0 < v) (hu : 0 < u) (hz : 0 ≤ z) (supply : z ≤ u)
    (hb : 0 < b) (le : b ≤ 1)
    (law : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ k x ∧ 0 < t x ∧ 0 ≤ s x ∧
      (t x)^2 = u^2 + k x*v^2 ∧ (s x)^2 = z^2 + k x*w^2)
    (density : b*v ≤ w → ∀ x ∈ Icc (0:ℝ) 1, 0 < σ x ∧ σ x < b^2 * ρ x)
    (c : ContinuousOn (fun x => σ x * (s x/w^2)) (Icc 0 1))
    (d : ContinuousOn (fun x => ρ x * (t x/v^2)) (Icc 0 1))
    (mass : (∫ x in (0:ℝ)..1, ρ x * (t x/v^2)) = ∫ x in (0:ℝ)..1, σ x * (s x/w^2)) :
    w < b*v := by
  by_contra! h
  have aux : ∀ x ∈ Icc (0:ℝ) 1, σ x * (s x/w^2) < ρ x * (t x/v^2) := by
    intro x hx
    obtain ⟨hk,ht,hs,e,f⟩ := law x hx
    obtain ⟨hp,hl⟩ := density h x hx
    have cmp := scaled_weight hv h hu hz hk ht hs supply e f hb le
    have lhs := mul_le_mul_of_nonneg_left cmp hp.le
    have rhs := mul_lt_mul_of_pos_right hl (div_pos ht (pow_pos hv 2))
    apply lt_of_mul_lt_mul_left _ (sq_nonneg b)
    linarith only [lhs,rhs]
  apply mass.not_gt
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one c d
  · exact fun x hx => (aux x ⟨hx.1.le,hx.2⟩).le
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,aux 0 (left_mem_Icc.mpr zero_le_one)⟩
end EnincaVortex.Engine
