# Tilt

[Source](Tilt.lean) · [Guide](../../README.md)

~~~lean
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.FundThmCalculus
open Set Filter Topology
-- See the supplement guide for assumptions and scope.
namespace EnincaVortex.Tilt
noncomputable section
def U (x z : ℝ) := -(3*x+x^2)*z
def V (y z : ℝ) := (1-3*y)*z
def W (x z : ℝ) := (3+x)*z^2
def P (n x z : ℝ) := 2*n*(3+x)*z-(54+30*x+6*x^2)*z^4/12+z^6/30
def A (n x z : ℝ) := -x*(3*x+x^2)*z^2-4*n*z+(5/2+x)*z^4
def B (x y z : ℝ) := -x*(1-3*y)*z^2
def C (x z : ℝ) := (x+x^2)*z^3-z^5/5

theorem ux (x z : ℝ) : deriv (fun s => U s z) x = -(3+2*x)*z := by
  have h := hasDerivAt_id' x
  unfold U
  rw [((((h.const_mul 3).add (h.pow 2)).neg).mul_const z).deriv]
  ring

theorem vy (y z : ℝ) : deriv (fun s => V s z) y = -3*z := by
  unfold V
  rw [((((hasDerivAt_id' y).const_mul 3).const_sub 1).mul_const z).deriv]
  ring

theorem wz (x z : ℝ) : deriv (W x) z = (3+x)*2*z := by
  unfold W
  rw [(((hasDerivAt_id' z).pow 2).const_mul (3+x)).deriv]
  ring

theorem incompressible (x y z : ℝ) : deriv (fun s => U s z) x +
    deriv (fun s => V s z) y + deriv (W x) z = 0 := by
  rw [ux,vy,wz]
  ring

theorem px (n x z : ℝ) : deriv (fun s => P n s z) x = 2*n*z-(30+12*x)*z^4/12 := by
  have h := hasDerivAt_id' x
  have h1 := ((h.const_add 3).const_mul (2*n)).mul_const z
  have h2 := ((((h.const_mul 30).const_add 54).add ((h.pow 2).const_mul 6)).mul_const
    (z^4)).div_const (12:ℝ)
  unfold P
  rw [((h1.sub h2).add_const (z^6/30)).deriv]
  ring

theorem pz (n x z : ℝ) : deriv (P n x) z =
    2*n*(3+x)-(54+30*x+6*x^2)*z^3/3+z^5/5 := by
  have h := hasDerivAt_id' z
  have h1 := h.const_mul (2*n*(3+x))
  have h2 := ((h.pow 4).const_mul (54+30*x+6*x^2)).div_const (12:ℝ)
  unfold P
  rw [((h1.sub h2).add ((h.pow 6).div_const (30:ℝ))).deriv]
  ring

theorem x_balance (n x z : ℝ) : A n x z + U x z * deriv (fun s => U s z) x +
    W x z * deriv (U x) z = -deriv (fun s => P n s z) x +
    n*(deriv (deriv (fun s => U s z)) x + deriv (deriv (U x)) z) := by
  have hz : deriv (U x) = fun _ => -(3*x+x^2) := by
    funext q
    unfold U
    rw [((hasDerivAt_id' q).const_mul (-(3*x+x^2))).deriv,mul_one]
  rw [show deriv (fun s => U s z) = _ from funext (fun q => ux q z), hz, px,
    (((((hasDerivAt_id' x).const_mul 2).const_add 3).neg).mul_const z).deriv,deriv_const]
  unfold A U W
  ring

theorem y_balance (n x y z : ℝ) : B x y z + V y z * deriv (fun s => V s z) y +
    W x z * deriv (V y) z = -deriv (fun _ : ℝ => P n x z) y +
    n*(deriv (deriv (fun s => V s z)) y + deriv (deriv (V y)) z) := by
  have hz : deriv (V y) = fun _ => 1-3*y := by
    funext q
    simpa [V] using ((hasDerivAt_id' q).const_mul (1-3*y)).deriv
  rw [show deriv (fun s => V s z) = _ from funext (fun q => vy q z), hz,
    deriv_const,deriv_const,deriv_const]
  unfold B V W
  ring

theorem wx (x z : ℝ) : deriv (fun s => W s z) x = z^2 := by
  simpa [W] using (((hasDerivAt_id' x).const_add 3).mul_const (z^2)).deriv

theorem z_balance (n x z : ℝ) : C x z + U x z * deriv (fun s => W s z) x +
    W x z * deriv (W x) z = -deriv (P n x) z +
    n*(deriv (deriv (fun s => W s z)) x + deriv (deriv (W x)) z) := by
  rw [show deriv (fun s => W s z) = _ from funext (fun q => wx q z),
    show deriv (W x) = _ from funext (fun q => wz x q),pz,deriv_const,
    ((hasDerivAt_id' z).const_mul ((3+x)*2)).deriv]
  unfold C U W
  ring

theorem compatible (n x y z : ℝ) :
    deriv (fun s => A n s z) x + deriv (fun s => B x s z) y + deriv (C x) z = 0 := by
  have h := hasDerivAt_id' x
  have h1 := ((h.neg.mul ((h.const_mul 3).add (h.pow 2))).mul_const (z^2)).sub_const (4*n*z)
  have h2 := ((((hasDerivAt_id' y).const_mul 3).const_sub 1).const_mul (-x)).mul_const (z^2)
  have h3 := (((hasDerivAt_id' z).pow 3).const_mul (x+x^2)).sub
    (((hasDerivAt_id' z).pow 5).div_const (5:ℝ))
  unfold A B C
  rw [(h1.add ((h.const_add (5/2)).mul_const (z^4))).deriv,h2.deriv,h3.deriv]
  ring

theorem wall (n x y : ℝ) : U x 0 = 0 ∧ V y 0 = 0 ∧ W x 0 = 0 ∧
    A n x 0 = 0 ∧ B x y 0 = 0 ∧ C x 0 = 0 := by
  simp [U,V,W,A,B,C]

theorem flux (x z : ℝ) (hx : -1 ≤ x) (hz : 0 < z) :
    0 < U (-1) z ∧ U 1 z < 0 ∧ 0 < V (-1) z ∧ V 1 z < 0 ∧ 0 < W x z := by
  unfold U V W
  exact ⟨by linarith,by linarith,by linarith,by linarith,mul_pos (by linarith) (pow_pos hz 2)⟩

theorem initial_curl (x y z : ℝ) :
    deriv (fun _ : ℝ => V y z) x - deriv (fun _ : ℝ => U x z) y = 0 := by simp

theorem tilt (n x y z : ℝ) :
    deriv (fun s => B s y z) x - deriv (fun _ : ℝ => A n x z) y = (3*y-1)*z^2 ∧
    (deriv (fun _ : ℝ => W x z) y - deriv (V y) z)*deriv (fun s => W s z) x +
    (deriv (U x) z - deriv (fun s => W s z) x)*deriv (fun _ : ℝ => W x z) y =
      (3*y-1)*z^2 := by
  rw [wx,deriv_const,deriv_const]
  unfold B V
  rw [((((hasDerivAt_id' x).neg).mul_const (1-3*y)).mul_const (z^2)).deriv,
      ((hasDerivAt_id' z).const_mul (1-3*y)).deriv]
  constructor <;> ring

def loop (L : ℝ) (u v : ℝ → ℝ → ℝ) :=
  ∫ s in (-L)..L, (u s (-L) - u s L + (v L s - v (-L) s))

theorem initial_loop (L z : ℝ) :
    loop L (fun x _ => U x z) (fun _ y => V y z) = 0 := by simp [loop]

theorem acceleration_loop (n L z : ℝ) :
    loop L (fun x _ => A n x z) (fun x y => B x y z) = -4*L^2*z^2 := by
  let f := fun s : ℝ => L*z^2*(3*s^2-2*s)
  let g := fun s : ℝ => A n s z - A n s z + (B L s z - B (-L) s z)
  have h : ∀ s ∈ uIcc (-L) L, HasDerivAt f (g s) s := by
    intro s _
    have d := hasDerivAt_id' s
    convert ((((d.pow 2).const_mul 3).sub (d.const_mul 2)).const_mul (L*z^2)) using 1
    dsimp only [g,B]
    ring
  have c : Continuous g := by
    simp only [g,sub_self,zero_add,B]
    exact ((continuous_const.mul (continuous_const.sub (continuous_const.mul
      continuous_id))).mul continuous_const).sub
      ((continuous_const.mul (continuous_const.sub (continuous_const.mul
      continuous_id))).mul continuous_const)
  change (∫ s in (-L)..L, g s) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (c.intervalIntegrable _ _)]
  dsimp only [f]
  ring

open MeasureTheory Metric
def edge (L : ℝ) (u v : ℝ → ℝ → ℝ) (s : ℝ) :=
  u s (-L) - u s L + (v L s - v (-L) s)

theorem onset {L z ε : ℝ} (hl : 0 < L) (hz : 0 < z) (he : 0 < ε)
    (u v : ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (m : ℝ → ℝ)
    (init : ∀ s, edge L (u 0) (v 0) s = 0)
    (acc : ∀ s, D 0 s = B L s z - B (-L) s z)
    (meas : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (edge L (u t) (v t))
      (volume.restrict (Ioc (-L) L)))
    (dm : AEStronglyMeasurable (D 0) (volume.restrict (Ioc (-L) L)))
    (im : Integrable m (volume.restrict (Ioc (-L) L)))
    (bd : ∀ᵐ s ∂volume.restrict (Ioc (-L) L), ∀ t ∈ ball (0:ℝ) ε, ‖D t s‖ ≤ m s)
    (diff : ∀ᵐ s ∂volume.restrict (Ioc (-L) L), ∀ t ∈ ball (0:ℝ) ε,
      HasDerivAt (fun q => edge L (u q) (v q) s) (D t s) t) :
    HasDerivAt (fun t => loop L (u t) (v t)) (-4*L^2*z^2) 0 ∧
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, loop L (u t) (v t) < 0 := by
  let G := fun t => edge L (u t) (v t)
  have ig : Integrable (G 0) (volume.restrict (Ioc (-L) L)) := by
    rw [show G 0 = fun _ => 0 from funext init]
    exact integrable_zero _ _ _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := D) he meas ig dm bd im diff).2
  have ll : -L ≤ L := by linarith
  have eval : (∫ s in Ioc (-L) L, D 0 s) = -4*L^2*z^2 := by
    rw [← intervalIntegral.integral_of_le ll]
    simpa only [loop,acc,sub_self,zero_add] using acceleration_loop 0 L z
  rw [eval] at h
  have hd : HasDerivAt (fun t => loop L (u t) (v t)) (-4*L^2*z^2) 0 := by
    simp only [loop,intervalIntegral.integral_of_le ll]
    exact h
  refine ⟨hd, ?_⟩
  have neg : -4*L^2*z^2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (pow_pos hl 2)) (pow_pos hz 2)
  have h0 : loop L (u 0) (v 0) = 0 := by
    change (∫ s in (-L)..L, edge L (u 0) (v 0) s) = 0
    simp [init]
  have e := hd.tendsto_slope_zero.eventually (gt_mem_nhds neg)
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp e)
  refine ⟨δ,hδ,?_⟩
  intro t ht
  have p := hh (y := t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact ht.2)
    (show t ≠ 0 from ht.1.ne')
  simp only [zero_add,h0,sub_zero,smul_eq_mul] at p
  by_contra! hnn
  exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr ht.1).le hnn)) p

theorem edge_rate (n L z s : ℝ) (u v : ℝ → ℝ → ℝ → ℝ)
    (hu : ∀ x y, HasDerivAt (fun t => u t x y) (A n x z) 0)
    (hv : ∀ x y, HasDerivAt (fun t => v t x y) (B x y z) 0) :
    HasDerivAt (fun t => edge L (u t) (v t) s) (B L s z - B (-L) s z) 0 := by
  simpa only [sub_self,zero_add,edge] using
    (((hu s (-L)).sub (hu s L)).add ((hv L s).sub (hv (-L) s)))

theorem gradient_loop (L : ℝ) (p px py : ℝ → ℝ → ℝ)
    (hx : ∀ x y, HasDerivAt (fun s => p s y) (px x y) x)
    (hy : ∀ x y, HasDerivAt (p x) (py x y) y)
    (hc : Continuous (edge L px py)) : loop L px py = 0 := by
  let f := fun s => p s (-L) - p s L + (p L s - p (-L) s)
  have h : ∀ s ∈ uIcc (-L) L, HasDerivAt f (edge L px py s) s :=
    fun s _ => ((hx s (-L)).sub (hx s L)).add ((hy L s).sub (hy (-L) s))
  change (∫ s in (-L)..L, edge L px py s) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  dsimp only [f]
  ring
end
end EnincaVortex.Tilt
~~~
