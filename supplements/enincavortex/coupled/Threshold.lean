import Rankine
import Profile
namespace EnincaVortex.Engine
open Set Real intervalIntegral EnincaVortex.Saturation EnincaVortex.Pressure
noncomputable section

variable {α β p q : ℝ → ℝ} {H L J a b B s : ℝ}

theorem falls (c : Continuous β) (pos : ∀ x, 0 < β x) (h : ℝ) :
    StrictAnti (head β h) := by
  intro x y l
  have i := c.intervalIntegrable (μ := MeasureTheory.volume) x y
  have e := integral_add_adjacent_intervals i (c.intervalIntegrable y h)
  have v := intervalIntegral_pos_of_pos i pos l
  unfold head
  linarith

theorem regular (c : Continuous β) (h : ℝ) : Continuous (head β h) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (integral_hasDerivAt_left (c.intervalIntegrable x h)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).continuousAt

theorem threshold (ca : Continuous α) (cb : Continuous β)
    (pa : ∀ x, 0 < α x) (pb : ∀ x, 0 < β x) (l : L < H)
    (gain : head α H L < head β H L) :
    ∃! t, t ∈ Ioo L H ∧ head β H t = head α H L := by
  have lo : head β H H < head α H L := by
    have z := falls ca pa H l
    simpa [head] using z
  obtain ⟨t,_,e⟩ := intermediate_value_Icc' l.le (regular cb H).continuousOn
    (show head α H L ∈ Icc (head β H H) (head β H L) from ⟨lo.le,gain.le⟩)
  have m := falls cb pb H
  exact ⟨t,⟨⟨m.lt_iff_lt.mp (e.symm ▸ gain : head β H t < head β H L),
    m.lt_iff_lt.mp (e.symm ▸ lo : head β H H < head β H t)⟩,e⟩,
    fun _ hu => m.injective (hu.2.trans e.symm)⟩

theorem faster (ca : Continuous α) (cb : Continuous β) (pb : ∀ x, 0 < β x)
    (hj : 0 < J) (f : Flow α p J a B H) (g : Flow β q J b B H)
    (e : head β H s = head α H (p 0)) :
    (q 0 < s ↔ J/a < J/b) ∧ (J/a < J/b ↔ b < a) ∧ (q 0 = s ↔ b = a) := by
  have k := f.energy ca
  have m := g.energy cb
  have x := div_pos hj f.core_pos
  have y := div_pos hj g.core_pos
  have d : J/a < J/b ↔ b < a := by
    rw [div_lt_div_iff f.core_pos g.core_pos,mul_lt_mul_left hj]
  refine ⟨?_,d,?_⟩
  · rw [← (falls cb pb H).lt_iff_lt,e,k,m,sub_lt_sub_iff_right]
    constructor <;> intro h <;> nlinarith
  · rw [← (falls cb pb H).injective.eq_iff,e,k,m]
    constructor
    · intro h
      have z : J/b = J/a := by nlinarith
      rw [div_eq_div_iff g.core_pos.ne' f.core_pos.ne'] at z
      exact (mul_left_cancel₀ hj.ne' z).symm
    · intro h
      rw [h]

theorem example_threshold :
    ∃! t, t ∈ Ioo (94000:ℝ) 96000 ∧ head (volume 2450) 96000 t = head (volume 0) 96000 94000 := by
  have h : (0:ℝ) < 2450 := by norm_num
  have c := volume_cont (le_refl 0)
  have d := volume_cont h.le
  apply threshold c d (volume_pos le_rfl) (volume_pos h.le) (by norm_num)
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num) c.continuousOn d.continuousOn
  · intro x _
    have a := eq_liquid (le_refl 0) x
    have b := eq_liquid h.le x
    unfold volume
    rcases lt_or_ge ((gas x).sat (gas x).T) ((gas x).vap (gas x).w) with hw|hd
    · exact ((gas x).volume (by norm_num) h hw a b).le
    rw [(gas x).clear le_rfl a hd,(gas x).clear h.le b hd]
    simp [Parcel.alpha,Parcel.factor]
  · exact ⟨95000,by norm_num [mem_Icc],(gas 95000).volume (by norm_num) h wet_center
      (eq_liquid le_rfl _) (eq_liquid h.le _)⟩
end
end EnincaVortex.Engine
