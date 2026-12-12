import Pressure
import Example

namespace EnincaVortex.Pressure
open Set Real Filter Topology EnincaVortex.Saturation
noncomputable section

-- Positive extension outside the physical pressure range.
def gas (s : ℝ) : Parcel :=
  { sample with p := max s 1, hp := lt_of_lt_of_le (by norm_num) (le_max_right s 1) }

def liquid (h s : ℝ) :=
  Classical.choose ((gas s).exists_equil (le_max_right h 0)).exists

theorem eq_liquid {h : ℝ} (hh : 0 ≤ h) (s : ℝ) :
    (gas s).Equil h (liquid h s) := by
  have e := Classical.choose_spec ((gas s).exists_equil (le_max_right h 0)).exists
  change (gas s).Equil (max h 0) (liquid h s) at e
  rwa [max_eq_left hh] at e

theorem gap_pressure (h q : ℝ) : Continuous (fun s => (gas s).gap h q) := by
  change Continuous (fun s : ℝ => max s 1 * (sample.w-q)/(sample.eps+(sample.w-q))
    - sample.sat (sample.T+h*q))
  exact (((continuous_id.max continuous_const).mul continuous_const).div_const _).sub
    continuous_const

theorem continuous_liquid {h : ℝ} (hh : 0 ≤ h) : Continuous (liquid h) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have e := eq_liquid hh s
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases hn : l < 0
    · exact eventually_of_forall fun x => hn.trans_le (eq_liquid hh x).1.1
    have li : l ∈ Icc 0 sample.w := ⟨le_of_not_gt hn,hl.le.trans e.1.2⟩
    have z := e.2.2.resolve_left (li.1.trans_lt hl).ne'
    have g : 0 < (gas s).gap h l :=
      z ▸ (gas s).decreasing hh li e.1 hl
    filter_upwards [(gap_pressure h l).continuousAt.eventually (lt_mem_nhds g)] with x hx
    by_contra! hxl
    have ex := eq_liquid hh x
    exact (not_lt_of_ge (((gas x).decreasing hh).antitoneOn ex.1 li hxl |>.trans ex.2.1)) hx
  · intro u hu
    by_cases hn : sample.w < u
    · exact eventually_of_forall fun x => lt_of_le_of_lt (eq_liquid hh x).1.2 hn
    have ui : u ∈ Icc 0 sample.w := ⟨e.1.1.trans hu.le,le_of_not_gt hn⟩
    have g := ((gas s).decreasing hh e.1 ui hu).trans_le e.2.1
    filter_upwards [(gap_pressure h u).continuousAt.eventually (gt_mem_nhds g)] with x hx
    by_contra! hxu
    have ex := eq_liquid hh x
    have z := ex.2.2.resolve_left ((e.1.1.trans_lt hu).trans_le hxu).ne'
    exact (not_lt_of_ge (z.ge.trans (((gas x).decreasing hh).antitoneOn ui ex.1 hxu))) hx

def volume (h s : ℝ) := (gas s).alpha 461 h (liquid h s)

theorem volume_cont {h : ℝ} (hh : 0 ≤ h) : Continuous (volume h) := by
  have hc := continuous_liquid hh
  have w : Continuous (fun s => sample.eps + (sample.w-liquid h s)) :=
    continuous_const.add (continuous_const.sub hc)
  have t : Continuous (fun s => sample.T+h*liquid h s) :=
    continuous_const.add (continuous_const.mul hc)
  have den : Continuous (fun s : ℝ => max s 1*(1+sample.w)) :=
    (continuous_id.max continuous_const).mul continuous_const
  exact (continuous_const.mul (w.mul t)).div den
    (fun s => (mul_pos (gas s).hp (show 0 < 1+sample.w by norm_num [sample])).ne')

theorem volume_pos {h : ℝ} (hh : 0 ≤ h) (s : ℝ) : 0 < volume h s :=
  div_pos (mul_pos (by norm_num) ((gas s).positive hh (eq_liquid hh s)))
    (mul_pos (gas s).hp (by norm_num [gas,sample]))

theorem center : gas 95000 = sample := by
  unfold gas sample
  simp [max_eq_left (show (1:ℝ) ≤ 95000 by norm_num)]

theorem wet_center : (gas 95000).sat (gas 95000).T < (gas 95000).vap (gas 95000).w := by
  rw [center]
  norm_num [Parcel.sat,Parcel.vap,sample]
end
end EnincaVortex.Pressure
