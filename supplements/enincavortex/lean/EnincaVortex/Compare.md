# Compare

[Source](Compare.lean) · [Guide](../../README.md)

~~~lean
import EnincaVortex.Latent
namespace EnincaVortex.LatentFlow
noncomputable section
open Set

theorem initial (b d a : ℝ) :
    rad b a 0 = a ∧ u b a 0 = -a/2 ∧ v b a 0 = a ∧
    rho b 0 = 1 ∧ temp b d a 0 = 1+a^2/2 ∧ liquid b a 0 = 0 := by
  simp [rad,u,v,rho,temp,liquid,R,S]
  ring

theorem inside (b x t : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Icc (0:ℝ) (1/8)) :
    x/R b t ∈ Ioc (0:ℝ) 1 ∧ rad b (x/R b t) t = x ∧ v b (x/R b t) t = speed b x t := by
  have h := (scales b t hb ht).1
  have hr : 0 < R b t := by linarith
  refine ⟨⟨div_pos hx.1 hr,(div_le_iff hr).mpr (by linarith [hx.2])⟩,?_,?_⟩
  · unfold rad
    field_simp [hr.ne']
  · unfold v speed
    rw [div_div, sq]

theorem swirl (b x t : ℝ) (hx : 0 < x) (hr : 0 < R b t) :
    deriv (fun s => s * speed b s t) x / x = 2/R b t^2 ∧ 0 < speed b x t := by
  refine ⟨?_,div_pos hx (pow_pos hr 2)⟩
  unfold speed
  have h := hasDerivAt_id' x
  rw [(h.mul (h.div_const (R b t^2))).deriv]
  field_simp [hr.ne',hx.ne']
  ring

theorem ordering (b x t : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) (hx : 0 < x)
    (ht : t ∈ Ioc (0:ℝ) (1/8)) :
    (speed 0 x t < speed b x t ↔ b < 0) ∧
    (speed b x t = speed 0 x t ↔ b = 0) ∧
    (speed b x t < speed 0 x t ↔ 0 < b) := by
  have ht' : t ∈ Icc (0:ℝ) (1/8) := ⟨ht.1.le,ht.2⟩
  have h0 : 0 < R 0 t := by linarith [(scales 0 t (by constructor <;> norm_num) ht').1]
  have hr : 0 < R b t := by linarith [(scales b t hb ht').1]
  have s (c d : ℝ) (hc : 0 < R c t) (hd : 0 < R d t) :
      speed c x t < speed d x t ↔ d < c := by
    unfold speed
    rw [div_lt_div_iff (pow_pos hc 2) (pow_pos hd 2),mul_lt_mul_left hx]
    have eq : R c t^2-R d t^2 = (c-d)*(t^3/6*(R c t+R d t)) := by
      unfold R
      ring
    have pos := mul_pos (div_pos (pow_pos ht.1 3) (by norm_num : (0:ℝ)<6)) (add_pos hc hd)
    rw [← sub_pos,eq,mul_pos_iff_of_pos_right pos, sub_pos]
  refine ⟨s 0 b h0 hr,?_,s b 0 hr h0⟩
  constructor
  · intro e
    exact le_antisymm (not_lt.mp (fun h => (s b 0 hr h0 |>.mpr h).ne e))
      (not_lt.mp (fun h => (s 0 b h0 hr |>.mpr h).ne e.symm))
  · intro e
    rw [e]

theorem gradient (b a t : ℝ) (hb : b ∈ Icc (-1:ℝ) 1)
    (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) (1/8)) :
    (0 < deriv (fun l => source b 1 l t) a ↔ b < 0) ∧
    (deriv (fun l => source b 1 l t) a < 0 ↔ 0 < b) := by
  have e : deriv (fun l => source b 1 l t) a = -b*((R b t+3*t*S b t)*a) := by
    unfold source
    rw [(((((hasDerivAt_id' a).pow 2).const_mul b).div_const 2).const_sub 1
      |>.const_mul (R b t+3*t*S b t)).deriv]
    ring
  obtain ⟨h,_,hs,_⟩ := scales b t hb ht
  have hp := mul_pos (show 0 < R b t+3*t*S b t by nlinarith [ht.1,ht.2]) ha
  rw [e,mul_pos_iff_of_pos_right hp,neg_mul, neg_lt_zero, mul_pos_iff_of_pos_right hp]
  exact ⟨by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith⟩

theorem criterion (b x t : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Ioc (0:ℝ) (1/8)) :
    let a := x/R b t
    0 < source b 1 a t ∧
    (speed 0 x t < speed b x t ↔ 0 < deriv (fun l => source b 1 l t) a) ∧
    (speed b x t < speed 0 x t ↔ deriv (fun l => source b 1 l t) a < 0) := by
  have h : t ∈ Icc (0:ℝ) (1/8) := ⟨ht.1.le,ht.2⟩
  have ha := (inside b x t hb hx h).1
  have g := gradient b _ t hb ha.1 h
  have o := ordering b x t hb hx.1 ht
  exact ⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (heating b _ t hb ⟨ha.1.le,ha.2⟩ h).1,
    o.1.trans g.1.symm,o.2.2.trans g.2.symm⟩

def energy (b d c a W t : ℝ) :=
  temp b d a t - liquid c a t + (u b a t^2 + v b a t^2 + W^2)/2

def flux (b d a t : ℝ) := rad b a t * p b d a t * u b a t

theorem work (b d a t : ℝ) (ha : 0 < a) (hr : 0 < R b t) :
    deriv (fun l => flux b d l t) a / a =
     p b d a t*(2*R b t*S b t) + u b a t * R b t * deriv (fun l => p b d l t) a := by
  have h := hasDerivAt_id' a
  unfold flux rad u
  rw [(((h.mul_const (R b t)).mul (dp b d a t)).mul (h.mul_const (S b t))).deriv,
      (dp b d a t).deriv]
  field_simp [ha.ne',hr.ne']
  ring

theorem total (b d c a W t : ℝ) (ha : 0 < a) (hr : 0 < R b t) :
    deriv (energy b d c a W) t + deriv (fun l => flux b d l t) a / a =
      source b d a t - source c 1 a t := by
  have hu := (motion b a t W hr).2.1
  have hv := angular b a t ha hr
  have kin := ((((hu.pow 2).add (hv.pow 2)).add_const (W^2)).div_const (2:ℝ))
  have g : a*b*t = v b a t^2/rad b a t - R b t*deriv (fun l => p b d l t) a := by
    have e := radial b d a t ha hr
    rw [hu.deriv] at e
    have e' : -deriv (fun l => p b d l t) a / (rho b t * R b t) =
        -(R b t*deriv (fun l => p b d l t) a) := by
      unfold rho
      field_simp [hr.ne']
      ring
    rw [e'] at e
    linarith
  unfold energy
  rw [(((thermal b d a t hr).sub (conversion c a t)).add kin).deriv, work b d a t ha hr,g]
  ring

theorem ablation (b a W t : ℝ) (hb : b ∈ Icc (-1:ℝ) 1)
    (ha : a ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) (1/8)) :
    deriv (energy b 1 b a W) t + deriv (fun l => flux b 1 l t) a / a = 0 ∧
    deriv (energy 0 0 b a W) t + deriv (fun l => flux 0 0 l t) a / a = -source b 1 a t ∧
    0 < source b 1 a t := by
  have hr : 0 < R b t := by linarith [(scales b t hb ht).1]
  have h0 : 0 < R 0 t := by linarith [(scales 0 t (by constructor <;> norm_num) ht).1]
  rw [total b 1 b a W t ha.1 hr,total 0 0 b a W t ha.1 h0]
  have hp := (heating b a t hb ⟨ha.1.le,ha.2⟩ ht).1
  exact ⟨sub_self _,by simp [source],by linarith⟩

theorem three_cases (x t : ℝ) (hx : x ∈ Ioc (0:ℝ) (1/2)) (ht : t ∈ Ioc (0:ℝ) (1/8)) :
    speed 1 x t < speed 0 x t ∧ speed 0 x t < speed (-1) x t ∧
    ∀ b ∈ Icc (-1:ℝ) 1, 0 < source b 1 (x/R b t) t := by
  refine ⟨(ordering 1 x t (by constructor <;> norm_num) hx.1 ht).2.2.mpr (by norm_num),
    (ordering (-1) x t (by constructor <;> norm_num) hx.1 ht).1.mpr (by norm_num),?_⟩
  intro b hb
  exact (criterion b x t hb hx ht).1

theorem uniform (a t : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) (1/8)) :
    0 < source 0 1 a t ∧ temp 0 0 a t < temp 0 1 a t ∧
    deriv (fun l => p 0 0 l t) a = deriv (fun l => p 0 1 l t) a := by
  have ht' : t ∈ Icc (0:ℝ) (1/8) := ⟨ht.1.le,ht.2⟩
  have hb : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h := (scales 0 t hb ht').1
  refine ⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (heating 0 a t hb ha ht').1,?_,?_⟩
  · unfold temp
    linarith [mul_pos ht.1 (show 0 < R 0 t by linarith)]
  · rw [(dp 0 0 a t).deriv,(dp 0 1 a t).deriv]

theorem dry (x t : ℝ) (hx : x ∈ Ioc (0:ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) (1/8)) :
    source 0 0 (x/R 0 t) t = 0 ∧ u 0 (x/R 0 t) t < 0 ∧
    0 < deriv (fun s => s * speed 0 s t) x / x ∧ 0 < speed 0 x t := by
  have hr : 0 < R 0 t := by linarith [(scales 0 t (by constructor <;> norm_num) ht).1]
  obtain ⟨h,h'⟩ := swirl 0 x t hx.1 hr
  rw [h]
  refine ⟨by simp [source], ?_, div_pos (by norm_num) (pow_pos hr 2), h'⟩
  exact mul_neg_of_pos_of_neg (div_pos hx.1 hr) (by unfold S; norm_num)

end
end EnincaVortex.LatentFlow
~~~
