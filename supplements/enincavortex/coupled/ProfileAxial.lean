import Axial
namespace EnincaVortex.Engine
open Set Real intervalIntegral
variable {α p : ℝ → ℝ} {a J B H r : ℝ}

theorem inside (f : Flow α p J a B H) (c : Continuous α) (hr : r ∈ Icc 0 a) :
    head α H (p r) = head α H (p 0) - (J*r/a^2)^2/2 := by
  have sub : Icc 0 r ⊆ Icc 0 B := Icc_subset_Icc le_rfl (hr.2.trans f.fits.le)
  have e := uIcc_of_le hr.1
  have d : ∀ t ∈ uIcc 0 r, HasDerivAt p (deriv p t) t :=
    fun t ht => (f.reg t (sub (e ▸ ht))).hasDerivAt
  have h := integral_comp_mul_deriv d (e.symm ▸ (f.slope.mono sub)) c
  have k : ∀ t ∈ uIcc 0 r, (α ∘ p) t * deriv p t = core J a t := by
    intro t ht
    rw [e] at ht
    exact (f.balance t (sub ht)).trans (if_pos (ht.2.trans hr.2))
  have g : ∀ t ∈ uIcc 0 r, HasDerivAt (fun x => J^2*x^2/(2*a^4)) (core J a t) t := by
    intro t _
    convert (((hasDerivAt_id' t).pow 2).const_mul (J^2)).div_const (2*a^4) using 1
    unfold core
    ring
  have cc : Continuous (core J a) := (continuous_const.mul continuous_id).div_const _
  rw [integral_congr (f := fun t => (α ∘ p) t * deriv p t) (g := core J a) k,
      integral_eq_sub_of_hasDerivAt g (cc.intervalIntegrable _ _)] at h
  have z := integral_add_adjacent_intervals
    (c.intervalIntegrable (μ := MeasureTheory.volume) (p 0) (p r)) (c.intervalIntegrable (p r) H)
  unfold head
  rw [← z,← h]
  ring

theorem profile_law (f : Flow α p J a B H) (c : Continuous α) (hr : r ∈ Icc 0 a)
    (u w : ℝ) (same : (w^2 + (J*r/a^2)^2)/2 - head α H (p r) = rim α p H J a u) :
    w^2 = u^2 + 2*((J/a)^2 - (J*r/a^2)^2) := by
  rw [inside f c hr,f.energy c,rim_value f c] at same
  linarith
end EnincaVortex.Engine
