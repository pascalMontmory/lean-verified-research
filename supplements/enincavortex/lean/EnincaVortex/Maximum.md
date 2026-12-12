# Maximum

[Source](Maximum.lean) · [Guide](../../README.md)

~~~lean
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter Topology
namespace EnincaVortex.Maximum
noncomputable section

theorem left_max {f : ℝ → ℝ} {a d : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ Icc 0 a, f x ≤ f a) (hd : HasDerivAt f d a) : 0 ≤ d := by
  by_contra! hn
  have he := hd.tendsto_slope_zero.eventually (gt_mem_nhds hn)
  obtain ⟨δ,hδ,he'⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp he)
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min ha hδ)
  obtain ⟨ba,bd⟩ := lt_min_iff.mp hb'
  have e := he' (y := -b) (by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos hb]; exact bd)
    (show -b ≠ 0 by linarith)
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
    (inv_nonpos.mpr (neg_nonpos.mpr hb.le))
    (sub_nonpos.mpr (h (a + -b) ⟨by linarith, by linarith⟩)))) e

theorem curvature {f g : ℝ → ℝ} {a b d : ℝ} (ha : 0 < a) (hb : a < b)
    (h : ∀ x ∈ Icc 0 b, f x ≤ f a)
    (hg : ∀ x ∈ Ioo 0 b, HasDerivAt f (g x) x)
    (hd : HasDerivAt g d a) : g a = 0 ∧ d ≤ 0 := by
  have hm : IsLocalMax f a := Filter.eventually_of_mem (Icc_mem_nhds ha hb) h
  have hz := hm.hasDerivAt_eq_zero (hg a ⟨ha,hb⟩)
  refine ⟨hz, ?_⟩
  by_contra! hn
  have he := hd.tendsto_slope_zero.eventually (lt_mem_nhds hn)
  obtain ⟨δ,hδ,he'⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp he)
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hb (show a < a + δ by linarith))
  obtain ⟨yb,yd⟩ := lt_min_iff.mp hy'
  have hf : ∀ x ∈ Icc a y, HasDerivAt f (g x) x :=
    fun x hx => hg x ⟨ha.trans_le hx.1,hx.2.trans_lt yb⟩
  obtain ⟨c,hc,ec⟩ := exists_hasDerivAt_eq_slope f g hy
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Ioo_subset_Icc_self hx))
  have cp := sub_pos.mpr hc.1
  have e := he' (y := c-a) (by rw [Real.dist_eq,sub_zero,abs_of_pos cp]; linarith [hc.2])
    (show c-a ≠ 0 from cp.ne')
  simp only [smul_eq_mul, add_sub_cancel, hz, sub_zero, ec] at e
  have hu := h y ⟨ha.le.trans hy.le,yb.le⟩
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr cp).le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_pos.mpr hy).le))) e

abbrev Field := ℝ → ℝ → ℝ → ℝ
def box (T R H : ℝ) := Icc (0:ℝ) T ×ˢ (Icc (0:ℝ) R ×ˢ Icc (0:ℝ) H)

structure Flow (F : Field) (T R H ν : ℝ) : Prop where
  visc : 0 ≤ ν
  cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (box T R H)
  top : ∀ t ∈ Ioc 0 T, ∀ r ∈ Ioo 0 R, HasDerivAt (F t r) 0 H
  eqn : ∀ t ∈ Ioc 0 T, ∀ r ∈ Ioo 0 R, ∀ z ∈ Ioo 0 H,
    ∃ (dt rr zz b w : ℝ) (g j : ℝ → ℝ),
      HasDerivAt (fun s => F s r z) dt t ∧
      (∀ x ∈ Ioo 0 R, HasDerivAt (fun s => F t s z) (g x) x) ∧
      (∀ x ∈ Ioo 0 H, HasDerivAt (F t r) (j x) x) ∧
      HasDerivAt g rr r ∧ HasDerivAt j zz z ∧ 0 ≤ w ∧
      dt + b*g r + w*j z = ν*(rr+zz)

theorem comparison {F : Field} {T R H ν k M : ℝ} (hf : Flow F T R H ν)
    (data : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 R, ∀ z ∈ Icc 0 H,
      t = 0 ∨ r = 0 ∨ r = R ∨ z = 0 → k*F t r z ≤ M)
    {s x y : ℝ} (hs : s ∈ Icc 0 T) (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 H) :
    k*F s x y ≤ M := by
  by_contra! h
  have hp : 0 < 1+s+y := by linarith [hs.1,hy.1]
  let e := (k*F s x y - M)/(1+s+y)
  have ep : 0 < e := div_pos (sub_pos.mpr h) hp
  have ee : e*(1+s+y) = k*F s x y - M := div_mul_cancel₀ _ hp.ne'
  let P := fun p : ℝ × ℝ × ℝ => k*F p.1 p.2.1 p.2.2 - e*(p.1+p.2.2)
  have pc : ContinuousOn P (box T R H) :=
    (continuousOn_const.mul hf.cont).sub
      (continuousOn_const.mul (continuous_fst.add
        (continuous_snd.comp continuous_snd)).continuousOn)
  have hc : IsCompact (box T R H) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have mem : (s,x,y) ∈ box T R H := ⟨hs,hx,hy⟩
  obtain ⟨⟨t,r,z⟩,⟨ht,hr,hz⟩,hm⟩ := hc.exists_isMaxOn ⟨_,mem⟩ pc
  have big : M < P (t,r,z) := lt_of_lt_of_le (by dsimp [P]; linarith) (hm mem)
  have hi : ¬ (t = 0 ∨ r = 0 ∨ r = R ∨ z = 0) := by
    intro bad
    dsimp [P] at big
    linarith [data t ht r hr z hz bad, mul_nonneg ep.le (add_nonneg ht.1 hz.1)]
  have it : t ∈ Ioc 0 T := ⟨lt_of_le_of_ne ht.1 (fun a => hi (.inl a.symm)),ht.2⟩
  have ir : r ∈ Ioo 0 R :=
    ⟨lt_of_le_of_ne hr.1 (fun a => hi (.inr (.inl a.symm))),
     lt_of_le_of_ne hr.2 (fun a => hi (.inr (.inr (.inl a))))⟩
  have zp := lt_of_le_of_ne hz.1 (fun a => hi (.inr (.inr (.inr a.symm))))
  have zm : ∀ q ∈ Icc 0 H, P (t,r,q) ≤ P (t,r,z) :=
    fun q hq => hm (show (t,r,q) ∈ box T R H from ⟨ht,hr,hq⟩)
  have iz : z ∈ Ioo 0 H := by
    refine ⟨zp,lt_of_le_of_ne hz.2 ?_⟩
    intro eq
    subst z
    have d := ((hf.top t it r ir).const_mul k).sub
      (((hasDerivAt_id' H).const_add t).const_mul e)
    have l := left_max zp zm d
    linarith
  obtain ⟨dt,rr,zz,b,w,g,j,ft,fr,fz,gr,jz,wp,pde⟩ := hf.eqn t it r ir z iz
  have tm : ∀ q ∈ Icc 0 t, P (q,r,z) ≤ P (t,r,z) :=
    fun q hq => hm (show (q,r,z) ∈ box T R H from ⟨⟨hq.1,hq.2.trans ht.2⟩,hr,hz⟩)
  have td := left_max it.1 tm ((ft.const_mul k).sub
    (((hasDerivAt_id' t).add_const z).const_mul e))
  have rm : ∀ q ∈ Icc 0 R, P (t,q,z) ≤ P (t,r,z) :=
    fun q hq => hm (show (t,q,z) ∈ box T R H from ⟨ht,hq,hz⟩)
  obtain ⟨er,cr⟩ := curvature ir.1 ir.2 rm
    (fun q hq => ((fr q hq).const_mul k).sub_const (e*(t+z))) (gr.const_mul k)
  obtain ⟨ez,cz⟩ := curvature iz.1 iz.2 zm
    (fun q hq => ((fz q hq).const_mul k).sub
      (((hasDerivAt_id' q).const_add t).const_mul e))
    ((jz.const_mul k).sub_const (e*1))
  have neg := mul_nonpos_of_nonneg_of_nonpos hf.visc (add_nonpos cr cz)
  linarith only [td,ep,neg,mul_nonneg wp ep.le,
    congrArg (fun q => k*q) pde,congrArg (fun q => b*q) er,congrArg (fun q => w*q) ez]

theorem no_swirl {v : Field} {T R H ν : ℝ}
    (hf : Flow (fun t r z => r*v t r z) T R H ν)
    (data : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 R, ∀ z ∈ Icc 0 H,
      t = 0 ∨ r = R ∨ z = 0 → v t r z = 0)
    {s x y : ℝ} (hs : s ∈ Icc 0 T) (hx : x ∈ Ioc 0 R) (hy : y ∈ Icc 0 H) :
    v s x y = 0 := by
  have aux (k : ℝ) : k * (x*v s x y) ≤ 0 := by
    refine comparison hf ?_ hs ⟨hx.1.le,hx.2⟩ hy
    intro t ht r hr z hz h
    by_cases h0 : r = 0
    · simp [h0]
    · rw [data t ht r hr z hz (h.imp_right (fun a => a.resolve_left h0))]
      simp
  have e : x*v s x y = 0 := by linarith [aux 1,aux (-1)]
  exact (mul_eq_zero.mp e).resolve_left hx.1.ne'

theorem radial {v g : ℝ → ℝ} {r a b : ℝ} (h : HasDerivAt v a r)
    (h' : HasDerivAt g b r) (ha : g r = a) :
    HasDerivAt (fun q => q*v q) (v r+r*a) r ∧
    HasDerivAt (fun q => v q+q*g q) (2*a+r*b) r := by
  constructor
  · simpa using (hasDerivAt_id' r).mul h
  · convert h.add ((hasDerivAt_id' r).mul h') using 1
    rw [ha]
    ring

theorem transport (r v vt vr vz vrr vzz u w ν : ℝ) (hr : 0 < r)
    (eq : vt + u*vr + w*vz + u*v/r = ν*(vrr + vr/r - v/r^2 + vzz)) :
    r*vt + (u+ν/r)*(v+r*vr) + w*(r*vz) = ν*((2*vr+r*vrr)+r*vzz) := by
  field_simp [hr.ne'] at eq ⊢
  apply mul_right_cancel₀ (pow_ne_zero 2 hr.ne')
  linarith only [eq]

def horizontal (a q z : ℝ) := -a*q*z
def up (a z : ℝ) := a*z^2
def pressure (a ν z : ℝ) := 2*ν*a*z-a^2*z^4/2

theorem partials (a q z : ℝ) :
    deriv (fun s => horizontal a s z) q = -a*z ∧
    deriv (horizontal a q) z = -a*q ∧
    deriv (up a) z = 2*a*z := by
  unfold horizontal up
  rw [(((hasDerivAt_id' q).const_mul (-a)).mul_const z).deriv,
      ((hasDerivAt_id' z).const_mul (-a*q)).deriv,
      (((hasDerivAt_id' z).pow 2).const_mul a).deriv]
  exact ⟨by ring,by ring,by ring⟩

theorem incompressible (a x y z : ℝ) :
    deriv (fun s => horizontal a s z) x + deriv (fun s => horizontal a s z) y +
      deriv (up a) z = 0 := by
  rw [(partials a x z).1,(partials a y z).1,(partials a x z).2.2]
  ring

theorem horizontal_balance (a q z ν : ℝ) :
    horizontal a q z * deriv (fun s => horizontal a s z) q +
    up a z * deriv (horizontal a q) z =
    ν * (deriv (deriv (fun s => horizontal a s z)) q + deriv (deriv (horizontal a q)) z) := by
  have h : deriv (fun s => horizontal a s z) = fun _ => -a*z :=
    funext (fun s => (partials a s z).1)
  have j : deriv (horizontal a q) = fun _ => -a*q :=
    funext (fun s => (partials a q s).2.1)
  rw [h,j,deriv_const,deriv_const]
  unfold horizontal up
  ring

theorem vertical_balance (a z ν : ℝ) :
    up a z * deriv (up a) z = -deriv (pressure a ν) z + ν * deriv (deriv (up a)) z := by
  have h : deriv (up a) = fun s => 2*a*s := funext (fun s => (partials a 0 s).2.2)
  unfold pressure
  rw [h,((hasDerivAt_id' z).const_mul (2*a)).deriv,
    (((hasDerivAt_id' z).const_mul (2*ν*a)).sub
      ((((hasDerivAt_id' z).pow 4).const_mul (a^2)).div_const (2:ℝ))).deriv]
  unfold up
  ring

theorem wall_and_flux (a x y z : ℝ) (ha : 0 < a) (hz : 0 < z) (hr : 0 < x^2+y^2) :
    horizontal a x 0 = 0 ∧ horizontal a y 0 = 0 ∧ up a 0 = 0 ∧
    0 < up a z ∧ x*horizontal a x z+y*horizontal a y z < 0 ∧
    x*horizontal a y z-y*horizontal a x z = 0 := by
  unfold horizontal up
  refine ⟨by ring,by ring,by ring,mul_pos ha (pow_pos hz 2),?_,by ring⟩
  nlinarith only [mul_pos (mul_pos ha hz) hr]

theorem vorticity (a x y z : ℝ) :
    deriv (fun _ : ℝ => up a z) y - deriv (horizontal a y) z = a*y ∧
    deriv (horizontal a x) z - deriv (fun _ : ℝ => up a z) x = -a*x ∧
    deriv (fun _ : ℝ => horizontal a y z) x -
      deriv (fun _ : ℝ => horizontal a x z) y = 0 := by
  rw [(partials a y z).2.1,(partials a x z).2.1]
  simp

theorem example_flow (a T R H ν : ℝ) (ha : 0 < a) (hn : 0 ≤ ν) :
    Flow (fun _ _ _ => 0) T R H ν := by
  refine ⟨hn,continuousOn_const,fun _ _ _ _ => hasDerivAt_const _ _,?_⟩
  intro t _ r _ z _
  refine ⟨0,0,0,-a*r*z+ν/r,up a z,fun _ => 0,fun _ => 0,
    hasDerivAt_const _ _, fun _ _ => hasDerivAt_const _ _,fun _ _ => hasDerivAt_const _ _,
    hasDerivAt_const _ _,hasDerivAt_const _ _,mul_nonneg ha.le (sq_nonneg z),?_⟩
  ring

theorem wall_normal (U V : ℝ → ℝ → ℝ → ℝ)
    (hu : ∀ x y, U x y 0 = 0) (hv : ∀ x y, V x y 0 = 0) (x y : ℝ) :
    deriv (fun s => V s y 0) x - deriv (fun s => U x s 0) y = 0 := by
  simp [hu,hv]

theorem angular_bound {v : Field} {T R H ν M : ℝ} (hm : 0 ≤ M)
    (hf : Flow (fun t r z => r*v t r z) T R H ν)
    (data : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 R, ∀ z ∈ Icc 0 H,
      t = 0 ∨ r = R ∨ z = 0 → |r*v t r z| ≤ M)
    {s x y : ℝ} (hs : s ∈ Icc 0 T) (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 H) :
    |x*v s x y| ≤ M := by
  have aux (k : ℝ) (hk : k = 1 ∨ k = -1) : k * (x*v s x y) ≤ M := by
    refine comparison hf ?_ hs hx hy
    intro t ht r hr z hz h
    by_cases h0 : r = 0
    · simpa [h0] using hm
    have d := abs_le.mp (data t ht r hr z hz (h.imp_right (fun a => a.resolve_left h0)))
    rcases hk with h1|h1 <;> rw [h1] <;> linarith [d.1,d.2]
  exact abs_le.mpr ⟨by linarith [aux (-1) (.inr rfl)],by linarith [aux 1 (.inl rfl)]⟩
end
end EnincaVortex.Maximum
~~~
