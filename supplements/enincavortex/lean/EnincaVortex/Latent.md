# Latent

[Source](Latent.lean) · [Guide](../../README.md)

~~~lean
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

-- See the supplement guide for assumptions and scope.
namespace EnincaVortex.LatentFlow
noncomputable section
open Set
def R (b t : ℝ) := 1-t/2+b*t^3/6
def S (b t : ℝ) := -1/2+b*t^2/2
def rad (b a t : ℝ) := a*R b t
def u (b a t : ℝ) := a*S b t
def v (b a t : ℝ) := a/R b t
def rho (b t : ℝ) := 1/R b t^2
def temp (b d a t : ℝ) := (1+a^2/2)/R b t^2+d*t*R b t-b*t*R b t*a^2/2
def p (b d a t : ℝ) := rho b t * temp b d a t
def source (b d a t : ℝ) :=
  (R b t+3*t*S b t)*(d-b*a^2/2)
def speed (b x t : ℝ) := x/R b t^2

theorem scales (b t : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (0:ℝ) (1/8)) :
    7/8 ≤ R b t ∧ R b t ≤ 1 ∧ -1 ≤ S b t ∧ S b t ≤ 0 := by
  have s : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have c : t^3 ≤ t := by nlinarith [mul_le_mul_of_nonneg_right s ht.1]
  have c1 := mul_le_mul_of_nonneg_right hb.1 (pow_nonneg ht.1 3)
  have c2 := mul_le_mul_of_nonneg_right hb.2 (pow_nonneg ht.1 3)
  have s1 := mul_le_mul_of_nonneg_right hb.1 (sq_nonneg t)
  have s2 := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg t)
  unfold R S
  exact ⟨by linarith [ht.2],by linarith [ht.1],by linarith,by linarith⟩

theorem dr (b t : ℝ) : HasDerivAt (R b) (S b t) t := by
  have h := hasDerivAt_id' t
  convert ((h.div_const 2).const_sub 1).add (((h.pow 3).const_mul b).div_const 6) using 1
  unfold S
  ring

theorem ds (b t : ℝ) : HasDerivAt (S b) (b*t) t := by
  convert ((((hasDerivAt_id' t).pow 2).const_mul b).div_const 2).const_add (-1/2) using 1
  ring

theorem motion (b a t W : ℝ) (hr : 0 < R b t) :
    HasDerivAt (rad b a) (u b a t) t ∧
    HasDerivAt (u b a) (a*b*t) t ∧
    HasDerivAt (fun s => s*W) W t ∧
    rad b a t * v b a t = a^2 ∧
    rho b t * rad b a t * deriv (fun l => rad b l t) a = a := by
  refine ⟨(dr b t).const_mul a, ?_, ?_, ?_, ?_⟩
  · convert (ds b t).const_mul a using 1
    ring
  · simpa using (hasDerivAt_id' t).mul_const W
  · unfold rad v
    field_simp [hr.ne']
    ring
  · unfold rad rho
    rw [((hasDerivAt_id' a).mul_const (R b t)).deriv]
    field_simp [hr.ne']
    ring

theorem dp (b d a t : ℝ) : HasDerivAt (fun l => p b d l t)
    (rho b t * (a/R b t^2-b*t*R b t*a)) a := by
  have h := (hasDerivAt_id' a).pow 2
  have f := (((h.div_const 2).const_add 1).div_const (R b t^2)).add_const (d*t*R b t)
  convert (f.sub ((h.const_mul (b*t*R b t)).div_const 2)).const_mul (rho b t) using 1
  ring

theorem radial (b d a t : ℝ) (ha : 0 < a) (hr : 0 < R b t) :
    deriv (u b a) t - v b a t^2/rad b a t =
      -deriv (fun l => p b d l t) a / (rho b t * R b t) := by
  rw [(motion b a t 0 hr).2.1.deriv,(dp b d a t).deriv]
  unfold v rad rho
  field_simp [hr.ne',ha.ne']
  ring

theorem angular (b a t : ℝ) (ha : 0 < a) (hr : 0 < R b t) :
    HasDerivAt (v b a) (-(u b a t * v b a t)/rad b a t) t := by
  convert (hasDerivAt_const t a).div (dr b t) hr.ne' using 1
  unfold u v rad
  field_simp [hr.ne',ha.ne']
  ring

theorem axial (b d a t W z : ℝ) :
    deriv (fun _ : ℝ => W) t = -deriv (fun _ : ℝ => p b d a t) z / rho b t := by simp

theorem thermal (b d a t : ℝ) (hr : 0 < R b t) :
    HasDerivAt (temp b d a) (source b d a t - p b d a t * (2*R b t*S b t)) t := by
  have h := hasDerivAt_id' t
  have f := (hasDerivAt_const t (1+a^2/2)).div ((dr b t).pow 2) (pow_ne_zero 2 hr.ne')
  have g := ((((h.const_mul b).mul (dr b t)).mul_const (a^2)).div_const 2)
  convert (f.add ((h.const_mul d).mul (dr b t))).sub g using 1
  unfold source p rho temp
  field_simp [hr.ne']
  ring

def liquid (b a t : ℝ) := (1-b*a^2/2)*(t-t^2+5*b*t^4/12)

theorem conversion (b a t : ℝ) : HasDerivAt (liquid b a) (source b 1 a t) t := by
  have h := hasDerivAt_id' t
  convert ((h.sub (h.pow 2)).add (((h.pow 4).const_mul (5*b)).div_const 12)).const_mul
    (1-b*a^2/2) using 1
  unfold source R S
  ring

theorem limits (b a : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    1/2 ≤ 1-b*a^2/2 ∧ 1-b*a^2/2 ≤ 3/2 := by
  have h : a^2 ≤ 1 := by nlinarith [ha.1,ha.2]
  have h1 := mul_le_mul_of_nonneg_right hb.1 (sq_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg a)
  exact ⟨by linarith,by linarith⟩

theorem heating (b a t : ℝ) (hb : b ∈ Icc (-1:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) (1/8)) :
    1/4 ≤ source b 1 a t ∧ source b 1 a t ≤ 3/2 := by
  obtain ⟨rl,ru,sl,su⟩ := scales b t hb ht
  obtain ⟨al,au⟩ := limits b a hb ha
  have l : 1/2 ≤ R b t+3*t*S b t := by nlinarith [ht.1,ht.2]
  have h : R b t+3*t*S b t ≤ 1 := by nlinarith [ht.1]
  unfold source
  constructor
  · nlinarith [mul_le_mul l al (by norm_num) (by linarith)]
  · nlinarith [mul_le_mul h au (by linarith) (by norm_num)]

theorem fraction (b a t : ℝ) (hb : b ∈ Icc (-1:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) (1/8)) :
    0 ≤ liquid b a t ∧ liquid b a t ≤ 3/16 := by
  obtain ⟨al,au⟩ := limits b a hb ha
  have t2 : t^2 ≤ t/8 := by nlinarith [ht.1,ht.2]
  have t4 : t^4 ≤ t^2 := by nlinarith [ht.2,sq_nonneg t]
  have h1 := mul_le_mul_of_nonneg_right hb.1 (pow_nonneg ht.1 4)
  have h2 := mul_le_mul_of_nonneg_right hb.2 (pow_nonneg ht.1 4)
  have l : 0 ≤ t-t^2+5*b*t^4/12 := by linarith [ht.1]
  have u1 : t-t^2+5*b*t^4/12 ≤ 1/8 := by linarith [ht.2,sq_nonneg t]
  exact ⟨mul_nonneg (by linarith) l,by unfold liquid; nlinarith [mul_le_mul au u1 l (by norm_num)]⟩

theorem physical (b d a t : ℝ) (hb : b ∈ Icc (-1:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) (1/8))
    (caseD : d=1 ∨ (d=0 ∧ b=0)) :
    0 < rho b t ∧ 0 < temp b d a t ∧ 0 < p b d a t := by
  have hr : 0 < R b t := by linarith [(scales b t hb ht).1]
  have hd : 0 ≤ d-b*a^2/2 := by
    rcases caseD with h|⟨h,h'⟩
    · linarith [(limits b a hb ha).1]
    · rw [h,h']; norm_num
  have hp : 0 < rho b t := div_pos (by norm_num) (pow_pos hr 2)
  have hT : 0 < temp b d a t := by
    unfold temp
    have h := div_pos (show 0 < 1+a^2/2 by nlinarith [sq_nonneg a]) (pow_pos hr 2)
    linarith [mul_nonneg (mul_nonneg ht.1 hr.le) hd]
  exact ⟨hp,hT,mul_pos hp hT⟩

end
end EnincaVortex.LatentFlow
~~~
