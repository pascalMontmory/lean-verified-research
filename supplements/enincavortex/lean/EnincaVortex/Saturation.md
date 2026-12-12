# Saturation

[Source](Saturation.lean) · [Guide](../../README.md)

~~~lean
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace EnincaVortex.Saturation
open Set Real
noncomputable section

structure Parcel where
  p : ℝ
  T : ℝ
  w : ℝ
  eps : ℝ
  E : ℝ
  K : ℝ
  Tref : ℝ
  hp : 0 < p
  ht : 0 < T
  hw : 0 ≤ w
  he : 0 < eps
  hE : 0 < E
  hK : 0 < K
  href : 0 < Tref

namespace Parcel
variable (P : Parcel)
def vap (v : ℝ) := P.p*v/(P.eps+v)
def sat (t : ℝ) := P.E*exp (P.K*(1/P.Tref-1/t))
def gap (h q : ℝ) := P.vap (P.w-q) - P.sat (P.T+h*q)
def Equil (h q : ℝ) := q ∈ Icc 0 P.w ∧ P.gap h q ≤ 0 ∧ (q=0 ∨ P.gap h q=0)

theorem vap_strict {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) : P.vap u < P.vap v := by
  unfold vap
  rw [div_lt_div_iff (add_pos_of_pos_of_nonneg P.he hu)
    (add_pos P.he (hu.trans_lt hv))]
  nlinarith only [mul_pos (mul_pos P.hp P.he) (sub_pos.mpr hv)]

theorem sat_strict {u v : ℝ} (hu : 0 < u) (hv : u < v) : P.sat u < P.sat v := by
  unfold sat
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_left
    (sub_lt_sub_left (one_div_lt_one_div_of_lt hu hv) _) P.hK)) P.hE

theorem gap_cont {h : ℝ} (hh : 0 ≤ h) : ContinuousOn (P.gap h) (Icc 0 P.w) := by
  intro q hq
  have v : ContinuousAt (fun x => P.w-x) q := continuousAt_const.sub continuousAt_id
  have t : ContinuousAt (fun x => P.T+h*x) q :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have dv := add_pos_of_pos_of_nonneg P.he (sub_nonneg.mpr hq.2)
  have dt := add_pos_of_pos_of_nonneg P.ht (mul_nonneg hh hq.1)
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_const.mul v).div (continuousAt_const.add v) dv.ne').sub
    (continuousAt_const.mul (continuousAt_const.mul (continuousAt_const.sub
      (continuousAt_const.div t dt.ne'))).exp)

theorem decreasing {h : ℝ} (hh : 0 ≤ h) : StrictAntiOn (P.gap h) (Icc 0 P.w) := by
  intro a ha b hb hab
  have f := P.vap_strict (sub_nonneg.mpr hb.2) (sub_lt_sub_left hab P.w)
  have t := add_pos_of_pos_of_nonneg P.ht (mul_nonneg hh ha.1)
  have g : P.sat (P.T+h*a) ≤ P.sat (P.T+h*b) := by
    rcases (add_le_add_left (mul_le_mul_of_nonneg_left hab.le hh) P.T).eq_or_lt with he|hl
    · exact le_of_eq (congrArg P.sat he)
    · exact (P.sat_strict t hl).le
  unfold gap
  linarith

theorem unique {h a b : ℝ} (hh : 0 ≤ h) (ha : P.Equil h a) (hb : P.Equil h b) : a=b := by
  rcases lt_trichotomy a b with l|e|g
  · have f := P.decreasing hh ha.1 hb.1 l
    have z := hb.2.2.resolve_left (ha.1.1.trans_lt l).ne'
    linarith [ha.2.1]
  · exact e
  · have f := P.decreasing hh hb.1 ha.1 g
    have z := ha.2.2.resolve_left (hb.1.1.trans_lt g).ne'
    linarith [hb.2.1]

theorem exists_equil {h : ℝ} (hh : 0 ≤ h) : ∃! q, P.Equil h q := by
  have endneg : P.gap h P.w < 0 := by
    unfold gap vap sat
    rw [sub_self,mul_zero,zero_div,zero_sub]
    exact neg_neg_of_pos (mul_pos P.hE (exp_pos _))
  by_cases e : P.gap h 0 ≤ 0
  · have z : P.Equil h 0 := ⟨⟨le_rfl,P.hw⟩,e,Or.inl rfl⟩
    exact ⟨0,z,fun _ hy => P.unique hh hy z⟩
  · obtain ⟨q,hq,eq⟩ := intermediate_value_Icc' P.hw (P.gap_cont hh)
      (show (0:ℝ) ∈ Icc (P.gap h P.w) (P.gap h 0) from ⟨endneg.le,le_of_not_ge e⟩)
    have z : P.Equil h q := ⟨hq,eq.le,Or.inr eq⟩
    exact ⟨q,z,fun _ hy => P.unique hh hy z⟩

theorem onset {h q : ℝ} (hh : 0 ≤ h) (hq : P.Equil h q) :
    0 < q ↔ P.sat P.T < P.vap P.w := by
  have e : P.gap h 0 = P.vap P.w-P.sat P.T := by simp [gap]
  constructor
  · intro l
    have f := P.decreasing hh ⟨le_rfl,P.hw⟩ hq.1 l
    linarith [hq.2.2.resolve_left l.ne']
  · intro f
    by_contra! nq
    have z := le_antisymm nq hq.1.1
    rw [z] at hq
    linarith [hq.2.1]

theorem clear {h q : ℝ} (hh : 0 ≤ h) (hq : P.Equil h q)
    (hd : P.vap P.w ≤ P.sat P.T) : q=0 := by
  exact le_antisymm (not_lt.mp (fun l => hd.not_lt ((P.onset hh hq).mp l))) hq.1.1

theorem dry {h q : ℝ} (hq : P.Equil h q) (hw : P.w=0) : q=0 := by
  exact le_antisymm (hq.1.2.trans hw.le) hq.1.1

theorem feedback {h a b : ℝ} (hh : 0 < h) (wet : P.sat P.T < P.vap P.w)
    (cold : P.Equil 0 a) (warm : P.Equil h b) :
    0 < b ∧ b < a ∧ P.T < P.T+h*b := by
  have l := (P.onset hh.le warm).mpr wet
  have t := lt_add_of_pos_right P.T (mul_pos hh l)
  have hg := warm.2.2.resolve_left l.ne'
  have e : 0 < P.gap 0 b := by
    unfold gap at hg ⊢
    rw [zero_mul,add_zero]
    linarith [P.sat_strict P.ht t]
  refine ⟨l,?_,t⟩
  by_contra! f
  have cmp := (P.decreasing (le_refl 0)).antitoneOn cold.1 warm.1 f
  linarith [cold.2.1]

-- Relative humidity at the upstream station, before any liquid appears.
def RH (p0 t0 : ℝ) := (p0*P.w/(P.eps+P.w))/P.sat t0

theorem upstream {h q p0 t0 : ℝ} (hh : 0 ≤ h) (hq : P.Equil h q)
    (hp0 : 0 < p0) :
    0 < q ↔ p0*P.sat P.T/(P.p*P.sat t0) < P.RH p0 t0 := by
  have sp : 0 < P.sat t0 := mul_pos P.hE (exp_pos _)
  have dp := add_pos_of_pos_of_nonneg P.he P.hw
  rw [P.onset hh hq]
  unfold RH vap
  rw [div_lt_div_iff (mul_pos P.hp sp) sp,lt_div_iff dp,div_mul_eq_mul_div,lt_div_iff dp]
  constructor
  · intro l
    linarith only [mul_lt_mul_of_pos_left l (mul_pos hp0 sp)]
  · intro l
    apply lt_of_mul_lt_mul_left _ (mul_pos hp0 sp).le
    linarith only [l]

end Parcel
end
end EnincaVortex.Saturation
~~~
