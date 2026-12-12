import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- engine-v1 R1–R2. The force law uses the regular extension at r=0.
namespace EnincaVortex.Engine
open Set Real intervalIntegral
noncomputable section

def speed (J a r : ℝ) := if r ≤ a then J*r/a^2 else J/r
def head (α : ℝ → ℝ) (H L : ℝ) := ∫ p in L..H, α p
def core (J a r : ℝ) := J^2*r/a^4
def outer (J r : ℝ) := J^2/r^3
def load (J a r : ℝ) := if r ≤ a then core J a r else outer J r

theorem peak {J a : ℝ} (hj : 0 < J) (ha : 0 < a) :
    speed J a a = J/a ∧ ∀ r : ℝ, 0 ≤ r → 0 ≤ speed J a r ∧ speed J a r ≤ J/a := by
  have e : J*a/a^2 = J/a := by field_simp [ha.ne']; ring
  refine ⟨by simp [speed,e],?_⟩
  intro r hr
  unfold speed
  split_ifs with h
  · exact ⟨div_nonneg (mul_nonneg hj.le hr) (sq_nonneg _),e ▸
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hj.le) (sq_nonneg a)⟩
  · have l := le_of_not_ge h
    exact ⟨div_nonneg hj.le hr,div_le_div_of_nonneg_left hj.le ha l⟩

theorem force (J a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    speed J a r ^ 2/r = load J a r := by
  unfold speed load core outer
  split_ifs
  · field_simp [ha.ne',hr.ne']
    ring
  · ring

theorem join (J a : ℝ) (ha : 0 < a) : core J a a = outer J a := by
  unfold core outer
  field_simp [ha.ne']
  ring

theorem inner_head (J a : ℝ) (ha : 0 < a) :
    (∫ r in (0:ℝ)..a, load J a r) = J^2/(2*a^2) := by
  have h : ∀ r ∈ uIcc 0 a, HasDerivAt (fun x => J^2*x^2/(2*a^4)) (load J a r) r := by
    intro r hr
    rw [uIcc_of_le ha.le] at hr
    rw [load,if_pos hr.2]
    convert (((hasDerivAt_id' r).pow 2).const_mul (J^2)).div_const (2*a^4) using 1
    unfold core
    ring
  have c : ContinuousOn (load J a) (Icc 0 a) := by
    have hc : Continuous (core J a) :=
      (continuous_const.mul continuous_id).div_const _
    exact hc.continuousOn.congr (fun r hr => if_pos hr.2)
  rw [integral_eq_sub_of_hasDerivAt h (c.intervalIntegrable_of_Icc ha.le)]
  simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div,sub_zero]
  field_simp [ha.ne']
  ring

theorem outer_head (J a B : ℝ) (ha : 0 < a) (hb : a < B) :
    (∫ r in a..B, load J a r) = J^2/(2*a^2)-J^2/(2*B^2) := by
  have e : EqOn (load J a) (outer J) (Icc a B) := by
    intro r hr
    rcases hr.1.eq_or_lt with h|h
    · subst r
      rw [load,if_pos le_rfl,join J a ha]
    · exact if_neg h.not_le
  have h : ∀ r ∈ uIcc a B, HasDerivAt (fun x => -(J^2)/(2*x^2)) (load J a r) r := by
    intro r hr
    rw [uIcc_of_le hb.le] at hr
    have pos := ha.trans_le hr.1
    rw [e hr]
    convert (hasDerivAt_const r (-(J^2))).div (((hasDerivAt_id' r).pow 2).const_mul 2)
      (mul_pos (by norm_num) (pow_pos pos 2)).ne' using 1
    unfold outer
    field_simp [pos.ne']
    ring
  have c : ContinuousOn (outer J) (Icc a B) :=
    continuousOn_const.div (continuousOn_id.pow 3)
      (fun r hr => (pow_pos (ha.trans_le hr.1) 3).ne')
  rw [integral_eq_sub_of_hasDerivAt h ((c.congr e).intervalIntegrable_of_Icc hb.le)]
  ring

structure Flow (α p : ℝ → ℝ) (J a B H : ℝ) : Prop where
  core_pos : 0 < a
  fits : a < B
  boundary : p B = H
  reg : ∀ r ∈ Icc 0 B, DifferentiableAt ℝ p r
  slope : ContinuousOn (deriv p) (Icc 0 B)
  balance : ∀ r ∈ Icc 0 B, α (p r)*deriv p r = load J a r

theorem Flow.energy {α p : ℝ → ℝ} {J a B H : ℝ} (f : Flow α p J a B H)
    (c : Continuous α) : head α H (p 0) = (J/a)^2 - (J/B)^2/2 := by
  have ha := f.core_pos
  have hb := f.fits
  have hp := ha.trans hb
  have e := uIcc_of_le hp.le
  have d : ∀ r ∈ uIcc 0 B, HasDerivAt p (deriv p r) r :=
    fun r hr => (f.reg r (e ▸ hr)).hasDerivAt
  have h := integral_comp_mul_deriv d (e.symm ▸ f.slope) c
  rw [f.boundary] at h
  have cc : ContinuousOn (load J a) (Icc 0 B) := by
    have pc : ContinuousOn p (Icc 0 B) :=
      fun r hr => (f.reg r hr).continuousAt.continuousWithinAt
    exact ((c.comp_continuousOn pc).mul f.slope).congr (fun r hr => (f.balance r hr).symm)
  unfold head
  rw [← h,integral_congr (f := fun r => (α ∘ p) r * deriv p r) (g := load J a) (fun r hr => f.balance r (e ▸ hr))]
  have l := (cc.mono (Icc_subset_Icc le_rfl hb.le)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ha.le
  have m := (cc.mono (Icc_subset_Icc ha.le le_rfl)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hb.le
  rw [← integral_add_adjacent_intervals l m,inner_head J a ha,outer_head J a B ha hb]
  field_simp [ha.ne',hp.ne']
  ring

end
end EnincaVortex.Engine
