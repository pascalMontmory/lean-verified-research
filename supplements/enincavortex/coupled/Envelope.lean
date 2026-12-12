import Switch
namespace EnincaVortex.Engine
open Set Real intervalIntegral

-- Bounds uniform over a whole half-interval of candidate peak speeds.
-- No monotonicity of the density function is used.
theorem upper_mass {R A k : ℝ → ℝ} {u v w : ℝ} (hu : 0 < u)
    (hv : 0 < v) (hw : v ≤ w)
    (shape : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ k x)
    (bound : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ R (work w x) ∧ R (work w x) ≤ A x)
    (c : ContinuousOn (integrand R k u w) (Icc 0 1))
    (d : ContinuousOn (fun x => A x * (axialSpeed k u v x / v^2)) (Icc 0 1)) :
    rate R k u w ≤ ∫ x in (0:ℝ)..1, A x * (axialSpeed k u v x / v^2) := by
  apply integral_mono_on zero_le_one (c.intervalIntegrable_of_Icc zero_le_one)
    (d.intervalIntegrable_of_Icc zero_le_one)
  intro x hx
  have hk := shape x hx
  have cmp := weight hv hw hu hu.le hk (sqrt_nonneg _) (sqrt_nonneg _) le_rfl
    (sq_sqrt (add_nonneg (sq_nonneg u) (mul_nonneg hk (sq_nonneg v))))
    (sq_sqrt (add_nonneg (sq_nonneg u) (mul_nonneg hk (sq_nonneg w))))
  exact (mul_le_mul_of_nonneg_left cmp (bound x hx).1).trans
    (mul_le_mul_of_nonneg_right (bound x hx).2 (div_nonneg (sqrt_nonneg _) (sq_nonneg _)))

theorem lower_mass {R A k : ℝ → ℝ} {u v w : ℝ} (hu : 0 < u)
    (hw : 0 < w) (hv : w ≤ v)
    (shape : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ k x)
    (bound : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ A x ∧ A x ≤ R (work w x))
    (c : ContinuousOn (integrand R k u w) (Icc 0 1))
    (d : ContinuousOn (fun x => A x * (axialSpeed k u v x / v^2)) (Icc 0 1)) :
    (∫ x in (0:ℝ)..1, A x * (axialSpeed k u v x / v^2)) ≤ rate R k u w := by
  apply integral_mono_on zero_le_one (d.intervalIntegrable_of_Icc zero_le_one)
    (c.intervalIntegrable_of_Icc zero_le_one)
  intro x hx
  have hk := shape x hx
  have cmp := weight hw hv hu hu.le hk (sqrt_nonneg _) (sqrt_nonneg _) le_rfl
    (sq_sqrt (add_nonneg (sq_nonneg u) (mul_nonneg hk (sq_nonneg w))))
    (sq_sqrt (add_nonneg (sq_nonneg u) (mul_nonneg hk (sq_nonneg v))))
  exact (mul_le_mul_of_nonneg_left cmp (bound x hx).1).trans
    (mul_le_mul_of_nonneg_right (bound x hx).2 (div_nonneg (sqrt_nonneg _) (sq_nonneg _)))

theorem bracket_root {M : ℝ} {F : ℝ → ℝ} {a b : ℝ} (l : a < b)
    (hc : ContinuousOn F (Icc a b)) (ha : M < F a) (hb : F b < M) :
    ∃ t ∈ Ioo a b, F t = M := by
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc' l.le hc (show M ∈ Icc (F b) (F a)
    from ⟨hb.le,ha.le⟩)
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,e⟩
  · intro h
    exact ha.ne (e.symm.trans (congrArg F h.symm))
  · intro h
    exact hb.ne ((congrArg F h.symm).trans e)
end EnincaVortex.Engine
