import Comparison
namespace EnincaVortex.Engine
open Set Real intervalIntegral EnincaVortex.Saturation
noncomputable section
variable {J a B H C : ℝ}

-- C = R_d T for isothermal dry air, H = pressure at B.
def dryP (J a B H C r : ℝ) :=
  H * exp (-(∫ x in r..B, load J a x)/C)

theorem load_cont (J : ℝ) (ha : 0 < a) : Continuous (load J a) := by
  have e : load J a = fun r => J^2*r/(max r a)^4 := by
    funext r
    unfold load core outer
    split_ifs with h
    · rw [max_eq_right h]
    · have l := lt_of_not_ge h
      rw [max_eq_left l.le]
      field_simp [(ha.trans l).ne']
      ring
  rw [e]
  exact (continuous_const.mul continuous_id).div
    ((continuous_id.max continuous_const).pow 4)
    (fun r => (pow_pos (ha.trans_le (le_max_right r a)) 4).ne')

theorem dry_positive (hh : 0 < H) (J a B C r : ℝ) : 0 < dryP J a B H C r :=
  mul_pos hh (exp_pos _)

theorem dry_gradient (ha : 0 < a) (J B H C r : ℝ) :
    HasDerivAt (dryP J a B H C) (dryP J a B H C r * (load J a r / C)) r := by
  have l := load_cont J ha
  have d := integral_hasDerivAt_left (l.intervalIntegrable r B)
    (l.stronglyMeasurableAtFilter _ _) l.continuousAt
  convert ((d.neg.div_const C).exp.const_mul H) using 1
  unfold dryP
  ring

theorem dry_solution (ha : 0 < a) (hb : a < B) (hh : 0 < H) (hc : 0 < C) (J : ℝ) :
    Flow (fun p => C/p) (dryP J a B H C) J a B H := by
  have d := dry_gradient ha J B H C
  have c : Continuous (dryP J a B H C) :=
    continuous_iff_continuousAt.mpr fun r => (d r).continuousAt
  refine ⟨ha,hb,by simp [dryP],fun r _ => (d r).differentiableAt,?_,?_⟩
  · exact (c.mul ((load_cont J ha).div_const C)).continuousOn.congr
      (fun r _ => (d r).deriv)
  · intro r _
    rw [(d r).deriv]
    field_simp [hc.ne',(dry_positive hh J a B C r).ne']
    ring

theorem dry_center (ha : 0 < a) (hb : a < B) (J H C : ℝ) :
    dryP J a B H C 0 = H * exp (-((J/a)^2 - (J/B)^2/2)/C) := by
  have l := load_cont J ha
  have i := l.intervalIntegrable (μ := MeasureTheory.volume) 0 a
  unfold dryP
  rw [← integral_add_adjacent_intervals i (l.intervalIntegrable a B),
    inner_head J a ha,outer_head J a B ha hb]
  ring_nf

theorem dry_depression (ha : 0 < a) (hb : a < B) (hh : 0 < H) (hc : 0 < C)
    (hj : 0 < J) : dryP J a B H C 0 < H := by
  rw [dry_center ha hb]
  have e : J/B < J/a := by
    rw [div_lt_div_iff (ha.trans hb) ha,mul_lt_mul_left hj]
    exact hb
  apply mul_lt_of_lt_one_right hh
  apply exp_lt_one_iff.mpr
  apply div_neg_of_neg_of_pos _ hc
  nlinarith [div_pos hj (ha.trans hb)]

theorem dry_rotating (ha : 0 < a) (hb : a < B) (hh : 0 < H) (hc : 0 < C)
    (hj : 0 < J) (P : Parcel) (water : P.w = 0) (h : ℝ) :
    Flow (fun p => C/p) (dryP J a B H C) J a B H ∧
    0 < speed J a a ∧ dryP J a B H C 0 < H ∧ (∀ q, P.Equil h q ↔ q = 0) := by
  refine ⟨dry_solution ha hb hh hc J,(peak hj ha).1.symm ▸ div_pos hj ha,
    dry_depression ha hb hh hc hj,?_⟩
  intro q
  refine ⟨fun e => P.dry e water,?_⟩
  rintro rfl
  refine ⟨⟨le_rfl,P.hw⟩,?_,Or.inl rfl⟩
  simp only [Parcel.gap,Parcel.vap,water,sub_zero,mul_zero,zero_div,zero_sub,
    neg_nonpos,Parcel.sat]
  exact (mul_pos P.hE (exp_pos _)).le
end
end EnincaVortex.Engine
