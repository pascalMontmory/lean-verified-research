# Example

[Source](Example.lean) · [Guide](../../README.md)

~~~lean
import EnincaVortex.Rotation
namespace EnincaVortex.Saturation
open Set Real
noncomputable section

def sample : Parcel :=
  ⟨95000,28315/100,1/100,622/1000,1228,5420,28315/100,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem bracket {h q l r : ℝ} (hh : 0 ≤ h) (e : sample.Equil h q)
    (hl : l ∈ Icc 0 sample.w) (hr : r ∈ Icc 0 sample.w)
    (lo : 0 < sample.gap h l) (hi : sample.gap h r < 0) : l < q ∧ q < r := by
  constructor
  · by_contra! hq
    linarith [(sample.decreasing hh).antitoneOn e.1 hl hq,e.2.1]
  · by_contra! hq
    have g := (sample.decreasing hh).antitoneOn hr e.1 hq
    rcases e.2.2 with z|z
    · have lr : l < r := by
        by_contra! hrl
        linarith [(sample.decreasing hh).antitoneOn hr hl hrl]
      linarith [hl.1]
    · linarith

theorem cold_range {a : ℝ} (e : sample.Equil 0 a) :
    185/100000 < a ∧ a < 186/100000 := by
  apply bracket (by norm_num) e
  all_goals norm_num [Parcel.gap,Parcel.vap,Parcel.sat,sample,mem_Icc]

theorem exp_bound (x : ℝ) (hx : x < 1) : exp x ≤ 1/(1-x) := by
  rw [le_div_iff (by linarith : 0 < 1-x)]
  have l := Real.add_one_le_exp (-x)
  have f := mul_le_mul_of_nonneg_left l (exp_pos x).le
  rw [← exp_add,add_neg_self,exp_zero] at f
  linarith

theorem warm_range {b : ℝ} (e : sample.Equil 2450 b) :
    72/100000 < b ∧ b < 80/100000 := by
  apply bracket (by norm_num) e
  · norm_num [sample,mem_Icc]
  · norm_num [sample,mem_Icc]
  · let x : ℝ := 5420*(1/(28315/100)-1/(28315/100+2450*(72/100000)))
    have h := exp_bound x (by dsimp [x]; norm_num)
    change 0 < sample.vap (sample.w-72/100000) - 1228 * exp x
    have v : 1228 * (1/(1-x)) < sample.vap (sample.w-72/100000) := by
      norm_num [x,Parcel.vap,sample]
    linarith
  · let x : ℝ := 5420*(1/(28315/100)-1/(28315/100+2450*(80/100000)))
    have h := Real.add_one_le_exp x
    change sample.vap (sample.w-80/100000) - 1228 * exp x < 0
    have v : sample.vap (sample.w-80/100000) < 1228 * (x+1) := by
      norm_num [x,Parcel.vap,sample]
    linarith

theorem factors {a b : ℝ} (ea : sample.Equil 0 a) (eb : sample.Equil 2450 b) :
    (10039/10000 : ℝ)^2 < sample.factor 2450 b/sample.factor 0 a ∧
    sample.factor 2450 b/sample.factor 0 a < (10044/10000 : ℝ)^2 := by
  obtain ⟨al,au⟩ := cold_range ea
  obtain ⟨bl,bu⟩ := warm_range eb
  have pos := sample.positive (le_refl 0) ea
  rw [lt_div_iff pos,div_lt_iff pos]
  have low := mul_le_mul (show (632/1000-80/100000 : ℝ) ≤ 632/1000-b by linarith)
    (show (28315/100+2450*(72/100000) : ℝ) ≤ 28315/100+2450*b by linarith)
    (by norm_num) (by linarith)
  have high := mul_le_mul (show (632/1000-b : ℝ) ≤ 632/1000-72/100000 by linarith)
    (show (28315/100+2450*b : ℝ) ≤ 28315/100+2450*(80/100000) by linarith)
    (by linarith) (by norm_num)
  dsimp only [Parcel.factor,sample]
  constructor <;> linarith

theorem speed_bounds {a b Rv r g u v : ℝ} (ea : sample.Equil 0 a)
    (eb : sample.Equil 2450 b) (hc : 0 < Rv) (hr : 0 < r) (hg : 0 < g)
    (e₀ : u^2 = r*sample.alpha Rv 0 a*g) (e₁ : v^2 = r*sample.alpha Rv 2450 b*g) :
    10039/10000 < |v/u| ∧ |v/u| < 10044/10000 := by
  have er := sample.ratio hc hr hg ea e₀ e₁
  rw [div_self hg.ne',one_mul,← div_pow] at er
  obtain ⟨hl,hu⟩ := factors ea eb
  rw [← er,← sq_abs (v/u)] at hl hu
  constructor <;> nlinarith [abs_nonneg (v/u)]

theorem reversal {a b Rv r g u v : ℝ} (ea : sample.Equil 0 a)
    (eb : sample.Equil 2450 b) (hc : 0 < Rv) (hr : 0 < r) (hg : 0 < g)
    (e₀ : u^2 = r*sample.alpha Rv 0 a*g)
    (e₁ : v^2 = r*sample.alpha Rv 2450 b*(99/100*g)) :
    |v| < |u| := by
  have er := sample.ratio hc hr hg ea e₀ e₁
  rw [show 99/100*g/g = 99/100 by field_simp [hg.ne']; ring] at er
  have h : v^2/u^2 < 1 := by linarith [(factors ea eb).2]
  have pos : 0 < u^2 := by
    rw [e₀]
    exact mul_pos (mul_pos hr (div_pos (mul_pos hc (sample.positive (le_refl 0) ea))
      (mul_pos sample.hp (by linarith [sample.hw])))) hg
  rw [← sq_lt_sq]
  simpa using (div_lt_iff pos).mp h
end
end EnincaVortex.Saturation
~~~
