import Rotation
import Mathlib.MeasureTheory.Integral.FundThmCalculus

-- Internal pressure-v1 P1. The profiles may differ between the two runs.
namespace EnincaVortex.Pressure
open Set Real EnincaVortex.Saturation
noncomputable section

def score (A B : ℝ) (v : ℝ → ℝ) := ∫ r in A..B, v r ^ 2 / r

structure Band (A B L H : ℝ) (α p v : ℝ → ℝ) : Prop where
  start : p A = L
  finish : p B = H
  range : MapsTo p (Icc A B) (Icc L H)
  reg : ∀ r ∈ Icc A B, DifferentiableAt ℝ p r
  slope : ContinuousOn (deriv p) (Icc A B)
  law : ∀ r ∈ Icc A B, v r ^ 2 / r = α (p r) * deriv p r

variable {A B L H : ℝ} {α β p q u v : ℝ → ℝ}

theorem Band.identity (b : Band A B L H α p u) (ab : A < B)
    (ca : ContinuousOn α (Icc L H)) :
    score A B u = ∫ s in L..H, α s := by
  have he : uIcc A B = Icc A B := uIcc_of_le ab.le
  have c : ContinuousOn α (p '' uIcc A B) :=
    ca.mono (by rw [he]; exact b.range.image_subset)
  have f := intervalIntegral.integral_comp_mul_deriv'
    (f := p) (f' := deriv p) (g := α) (a := A) (b := B)
    (fun x hx => (b.reg x (he ▸ hx)).hasDerivAt) (he.symm ▸ b.slope) c
  rw [b.start,b.finish] at f
  refine Eq.trans ?_ f
  apply intervalIntegral.integral_congr
  intro r hr
  exact b.law r (he ▸ hr)

theorem Band.regular (b : Band A B L H α p u) (ca : ContinuousOn α (Icc L H)) :
    ContinuousOn (fun r => u r ^ 2 / r) (Icc A B) := by
  have cp : ContinuousOn p (Icc A B) :=
    fun r hr => (b.reg r hr).continuousAt.continuousWithinAt
  exact ((ca.comp cp b.range).mul b.slope).congr b.law

theorem somewhere (ab : A < B) (ap : 0 < A)
    (c : Band A B L H α p u) (d : Band A B L H β q v)
    (ca : ContinuousOn α (Icc L H)) (cb : ContinuousOn β (Icc L H))
    (h : score A B u < score A B v) :
    ∃ r ∈ Icc A B, |u r| < |v r| := by
  by_contra! no
  apply h.not_le
  apply intervalIntegral.integral_mono_on ab.le
    ((d.regular cb).intervalIntegrable_of_Icc ab.le)
    ((c.regular ca).intervalIntegrable_of_Icc ab.le)
  intro r hr
  exact div_le_div_of_nonneg_right (sq_le_sq.mpr (no r hr)) (ap.le.trans hr.1)

theorem heat_gain (ap : 0 < A) (ab : A < B) (lh : L < H)
    (P : ℝ → Parcel) (a b : ℝ → ℝ) {h Rv : ℝ} (hh : 0 < h) (hr : 0 < Rv)
    (linked : ∀ s ∈ Icc L H, (P s).p = s ∧
      (P s).Equil 0 (a s) ∧ (P s).Equil h (b s) ∧
      α s = (P s).alpha Rv 0 (a s) ∧ β s = (P s).alpha Rv h (b s))
    (wet : ∃ s ∈ Icc L H, (P s).sat (P s).T < (P s).vap (P s).w)
    (ca : ContinuousOn α (Icc L H)) (cb : ContinuousOn β (Icc L H))
    (c : Band A B L H α p u) (d : Band A B L H β q v) :
    score A B u < score A B v ∧ ∃ r ∈ Icc A B, |u r| < |v r| := by
  have hlt : ∀ s ∈ Icc L H, (P s).sat (P s).T < (P s).vap (P s).w → α s < β s := by
    intro s hs hw
    obtain ⟨_,ec,ed,e,f⟩ := linked s hs
    rw [e,f]
    exact (P s).volume hr hh hw ec ed
  have gain : score A B u < score A B v := by
    rw [c.identity ab ca,d.identity ab cb]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt lh ca cb
    · intro s hs
      have hi : s ∈ Icc L H := ⟨hs.1.le,hs.2⟩
      rcases lt_or_ge ((P s).sat (P s).T) ((P s).vap (P s).w) with hw|hd
      · exact (hlt s hi hw).le
      obtain ⟨_,ec,ed,e,f⟩ := linked s hi
      rw [e,f,(P s).clear (le_refl 0) ec hd,(P s).clear hh.le ed hd]
      simp [Parcel.alpha,Parcel.factor]
    · obtain ⟨s,hs,hw⟩ := wet
      exact ⟨s,hs,hlt s hs hw⟩
  exact ⟨gain,somewhere ab ap c d ca cb gain⟩

end
end EnincaVortex.Pressure
