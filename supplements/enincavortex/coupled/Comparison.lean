import ProfileAxial
namespace EnincaVortex.Engine
open Set intervalIntegral

-- At normalized squared radius x, k=2*(1-x) for uniform head, k=0 for plug flow.
theorem weight {v w u z t s k : ℝ} (hv : 0 < v) (hw : v ≤ w)
    (_hu : 0 < u) (hz : 0 ≤ z) (_hk : 0 ≤ k) (ht : 0 ≤ t) (_hs : 0 ≤ s)
    (supply : z ≤ u) (one : t^2 = u^2 + k*v^2) (two : s^2 = z^2 + k*w^2) :
    s/w^2 ≤ t/v^2 := by
  have pw := hv.trans_le hw
  have vv : v^2 ≤ w^2 := by nlinarith only [hv,hw]
  have zz : z^2 ≤ u^2 := by nlinarith only [hz,supply]
  have e : s^2*v^2 ≤ t^2*w^2 := by
    rw [one,two]
    linarith only [mul_le_mul zz vv (sq_nonneg v) (sq_nonneg u)]
  have l : s*v ≤ t*w := by
    by_contra! h
    have r := mul_self_lt_mul_self (mul_nonneg ht pw.le) h
    linarith only [e,r]
  rw [div_le_div_iff (pow_pos pw 2) (pow_pos hv 2)]
  linarith only [mul_le_mul l hw hv.le (mul_nonneg ht pw.le)]

theorem no_acceleration {v w u z : ℝ} {k t s ρ σ : ℝ → ℝ}
    (hv : 0 < v) (hu : 0 < u) (hz : 0 ≤ z) (supply : z ≤ u)
    (law : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ k x ∧ 0 < t x ∧ 0 ≤ s x ∧
      (t x)^2 = u^2 + k x*v^2 ∧ (s x)^2 = z^2 + k x*w^2)
    (density : ∀ x ∈ Icc (0:ℝ) 1, 0 < σ x ∧ σ x ≤ ρ x)
    (strict : ∃ x ∈ Icc (0:ℝ) 1, σ x < ρ x)
    (c : ContinuousOn (fun x => σ x * (s x/w^2)) (Icc 0 1))
    (d : ContinuousOn (fun x => ρ x * (t x/v^2)) (Icc 0 1))
    (mass : (∫ x in (0:ℝ)..1, ρ x * (t x/v^2)) = ∫ x in (0:ℝ)..1, σ x * (s x/w^2)) :
    w < v := by
  by_contra! h
  have aux : ∀ x ∈ Icc (0:ℝ) 1, s x/w^2 ≤ t x/v^2 := by
    intro x hx
    obtain ⟨hk,ht,hs,e,f⟩ := law x hx
    exact weight hv h hu hz hk ht.le hs supply e f
  apply mass.not_gt
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one c d
  · intro x hx
    have hi : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
    obtain ⟨hp,hl⟩ := density x hi
    exact (mul_le_mul_of_nonneg_left (aux x hi) hp.le).trans
      (mul_le_mul_of_nonneg_right hl (div_pos (law x hi).2.1 (pow_pos hv 2)).le)
  · obtain ⟨x,hx,lt⟩ := strict
    exact ⟨x,hx,(mul_le_mul_of_nonneg_left (aux x hx) (density x hx).1.le).trans_lt
      (mul_lt_mul_of_pos_right lt (div_pos (law x hx).2.1 (pow_pos hv 2)))⟩
end EnincaVortex.Engine
