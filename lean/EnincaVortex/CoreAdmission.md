# EnincaVortex/CoreAdmission — source et preuves en Markdown

[Source Lean](CoreAdmission.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `bff080b83b6892b536ab5f5478fb377086892d11800be962022e4d6648d32421`.
- Déclarations de ce fichier dans le catalogue : **16**.
- Recompilation et audit du projet terminés : `2026-12-17T23:57:18.664786+00:00`.

## Énoncés indexés

- `EnincaVortex.CoreAdmission.den_pos`
- `EnincaVortex.CoreAdmission.smooth_fields`
- `EnincaVortex.CoreAdmission.pressure_formula`
- `EnincaVortex.CoreAdmission.width_deriv`
- `EnincaVortex.CoreAdmission.profile_deriv`
- `EnincaVortex.CoreAdmission.transport`
- `EnincaVortex.CoreAdmission.planar_deriv`
- `EnincaVortex.CoreAdmission.velocity_deriv`
- `EnincaVortex.CoreAdmission.pressure_deriv`
- `EnincaVortex.CoreAdmission.euler`
- `EnincaVortex.CoreAdmission.curl_formula`
- `EnincaVortex.CoreAdmission.axis_rotation`
- `EnincaVortex.CoreAdmission.side_trace`
- `EnincaVortex.CoreAdmission.initial_data`
- `EnincaVortex.CoreAdmission.limits`
- `EnincaVortex.CoreAdmission.cylinder_certificate`

## Portée enregistrée

Dénominateur strictement positif. d₀\>0, s≥0.

Régularité jointe de U,V,W,P au point (t,x,y,z), axe inclus. d₀\>0.

Égalité entre la pression codée avec KB/2 et la forme de B1. Identité réelle avec inverse totalisé. Interprétation classique pour D≠0.

Dérivée temporelle effective de d. a,d₀,t réels.

Dérivées effectives de B en t et s. d₀\>0, s≥0.

Équation de transport de B exprimée avec deriv. d₀\>0, s≥0.

Dérivées de B(t,x²+y²) en x et y. d₀\>0.

Douze dérivées des trois composantes de vitesse en t,x,y,z. d₀\>0.

Trois composantes du gradient spatial de P. d₀\>0.

Divergence nulle et trois composantes de la quantité de mouvement instationnaire. d₀\>0. Identités pour ρ constant réel, interprétation physique pour ρ\>0.

Composante axiale du rotationnel calculée par dérivation. d₀\>0, K quelconque.

Sur l’axe, U=V=0 et vorticité axiale égale à 2K/d et non nulle. d₀\>0, K≠0.

Composantes radiale et tangentielle au côté, sans conclusion de signe isolée. R\>0, x²+y²=R². Quotients classiques pour D≠0.

Valeurs explicites de la vitesse et de la pression initiales. Identités totalisées à t=0, lecture classique pour s+d₀≠0.

K=0 supprime la rotation axiale, a=0 supprime les vitesses normales et d₀=0 annule D sur l’axe. d₀\>0 dans les deux premiers tests. Le dernier évalue séparément d(a,0,t).

Même témoin sur le cylindre fermé, régularité, Euler, rotation, traces, signes des flux massiques surfaciques et initialisation. a,d₀,ρ,R,H,T\>0, K≠0, p₀ réel. Fluide sec incompressible, viscosité et force nulles, sol glissant.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! EV-DRY002-B, ev-source-dry002-core-v1, B1–B5.
Dry unsteady Euler flow. Slip at the floor, swirl supplied initially and at inflow. -/
namespace EnincaVortex.CoreAdmission
noncomputable section

def d (a b t : ℝ) : ℝ := b * Real.exp (-2*a*t)
def B (a b k t s : ℝ) : ℝ := k / (s + d a b t)
def Bt (a b k t s : ℝ) : ℝ := 2*a*k*d a b t / (s+d a b t)^2
def Bs (a b k t s : ℝ) : ℝ := -k / (s+d a b t)^2
def U (a b k t x y _z : ℝ) : ℝ := -a*x - B a b k t (x^2+y^2)*y
def V (a b k t x y _z : ℝ) : ℝ := B a b k t (x^2+y^2)*x - a*y
def W (a _t _x _y z : ℝ) : ℝ := 2*a*z
def P (a b k ρ p t x y z : ℝ) : ℝ :=
  p - ρ*(a^2*(x^2+y^2)/2 + k/2*B a b k t (x^2+y^2) + 2*a^2*z^2)

abbrev Point := ℝ × ℝ × ℝ × ℝ
abbrev Field := ℝ → ℝ → ℝ → ℝ → ℝ
def joint (f : Field) (q : Point) := f q.1 q.2.1 q.2.2.1 q.2.2.2
def dt (f : Field) (t x y z : ℝ) := deriv (fun r => f r x y z) t
def dx (f : Field) (t x y z : ℝ) := deriv (fun r => f t r y z) x
def dy (f : Field) (t x y z : ℝ) := deriv (fun r => f t x r z) y
def dz (f : Field) (t x y z : ℝ) := deriv (fun r => f t x y r) z
def M (a b k : ℝ) (f : Field) (t x y z : ℝ) :=
  dt f t x y z + U a b k t x y z * dx f t x y z +
    V a b k t x y z * dy f t x y z + W a t x y z * dz f t x y z

theorem den_pos (a b t s : ℝ) (hb : 0 < b) (hs : 0 ≤ s) : 0 < s+d a b t :=
  add_pos_of_nonneg_of_pos hs (mul_pos hb (Real.exp_pos _))

def Smooth (a b k ρ p : ℝ) (q : Point) : Prop :=
  ContDiffAt ℝ ⊤ (joint (U a b k)) q ∧ ContDiffAt ℝ ⊤ (joint (V a b k)) q ∧
  ContDiffAt ℝ ⊤ (joint (W a)) q ∧ ContDiffAt ℝ ⊤ (joint (P a b k ρ p)) q

theorem smooth_fields (a b k ρ p : ℝ) (q : Point) (hb : 0 < b) :
    Smooth a b k ρ p q := by
  have ht : ContDiffAt ℝ ⊤ (fun r : Point => r.1) q := contDiffAt_id.fst
  have hx : ContDiffAt ℝ ⊤ (fun r : Point => r.2.1) q := contDiffAt_id.snd.fst
  have hy : ContDiffAt ℝ ⊤ (fun r : Point => r.2.2.1) q := contDiffAt_id.snd.snd.fst
  have hz : ContDiffAt ℝ ⊤ (fun r : Point => r.2.2.2) q := contDiffAt_id.snd.snd.snd
  have hs := (hx.pow 2).add (hy.pow 2)
  have hd : ContDiffAt ℝ ⊤ (fun r : Point => d a b r.1) q :=
    contDiffAt_const.mul (contDiffAt_const.mul ht).exp
  have hB : ContDiffAt ℝ ⊤ (fun r : Point => B a b k r.1 (r.2.1^2+r.2.2.1^2)) q :=
    contDiffAt_const.div (hs.add hd)
      (den_pos a b q.1 (q.2.1^2+q.2.2.1^2) hb (by positivity)).ne'
  exact ⟨(contDiffAt_const.mul hx).sub (hB.mul hy), (hB.mul hx).sub (contDiffAt_const.mul hy),
    contDiffAt_const.mul hz, contDiffAt_const.sub (contDiffAt_const.mul
      ((((contDiffAt_const.mul hs).div contDiffAt_const (by norm_num : (2:ℝ) ≠ 0)).add
        (contDiffAt_const.mul hB)).add (contDiffAt_const.mul (hz.pow 2))))⟩

theorem pressure_formula (a b k ρ p t x y z : ℝ) :
    P a b k ρ p t x y z =
    p - ρ*(a^2*(x^2+y^2)/2 + k^2/(2*(x^2+y^2+d a b t)) + 2*a^2*z^2) := by
  unfold P B
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem width_deriv (a b t : ℝ) : HasDerivAt (d a b) (-2*a*d a b t) t := by
  convert (((hasDerivAt_id t).const_mul (-2*a)).exp.const_mul b) using 1
  dsimp [d]
  ring

theorem profile_deriv (a b k t s : ℝ) (hb : 0 < b) (hs : 0 ≤ s) :
    HasDerivAt (fun r => B a b k r s) (Bt a b k t s) t ∧
    HasDerivAt (B a b k t) (Bs a b k t s) s := by
  have hn := (den_pos a b t s hb hs).ne'
  constructor
  · convert (hasDerivAt_const t k).div ((width_deriv a b t).const_add s) hn using 1
    dsimp [Bt]
    ring
  · convert (hasDerivAt_const s k).div ((hasDerivAt_id s).add_const (d a b t)) hn using 1
    simp [Bs]

theorem transport (a b k t s : ℝ) (hb : 0 < b) (hs : 0 ≤ s) :
    deriv (fun r => B a b k r s) t - 2*a*s*deriv (B a b k t) s = 2*a*B a b k t s := by
  obtain ⟨ht,hS⟩ := profile_deriv a b k t s hb hs
  rw [ht.deriv,hS.deriv]
  have hn := (den_pos a b t s hb hs).ne'
  unfold Bt Bs B
  field_simp
  ring

theorem planar_deriv (a b k t x y : ℝ) (hb : 0 < b) :
    HasDerivAt (fun r => B a b k t (r^2+y^2)) (Bs a b k t (x^2+y^2)*(2*x)) x ∧
    HasDerivAt (fun r => B a b k t (x^2+r^2)) (Bs a b k t (x^2+y^2)*(2*y)) y := by
  have h := (profile_deriv a b k t (x^2+y^2) hb (by positivity)).2
  constructor
  · convert h.comp x (((hasDerivAt_id x).pow 2).add_const (y^2)) using 1
    simp
  · convert h.comp y (((hasDerivAt_id y).pow 2).const_add (x^2)) using 1
    simp

theorem velocity_deriv (a b k t x y z : ℝ) (hb : 0 < b) :
    let c := B a b k t (x^2+y^2)
    let e := Bs a b k t (x^2+y^2)
    let g := Bt a b k t (x^2+y^2)
    dt (U a b k) t x y z = -(g*y) ∧
    dx (U a b k) t x y z = -a-e*(2*x)*y ∧
    dy (U a b k) t x y z = -(e*(2*y)*y+c) ∧
    dz (U a b k) t x y z = 0 ∧
    dt (V a b k) t x y z = g*x ∧
    dx (V a b k) t x y z = e*(2*x)*x+c ∧
    dy (V a b k) t x y z = e*(2*y)*x-a ∧
    dz (V a b k) t x y z = 0 ∧
    dt (W a) t x y z = 0 ∧ dx (W a) t x y z = 0 ∧
    dy (W a) t x y z = 0 ∧ dz (W a) t x y z = 2*a := by
  obtain ⟨hx,hy⟩ := planar_deriv a b k t x y hb
  have ht := (profile_deriv a b k t (x^2+y^2) hb (by positivity)).1
  refine ⟨((ht.mul_const y).const_sub (-a*x)).deriv, ?_, ?_, ?_,
    ((ht.mul_const x).sub_const (a*y)).deriv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert (((hasDerivAt_id x).const_mul (-a)).sub (hx.mul_const y)).deriv using 1
    simp
  · convert ((hy.mul (hasDerivAt_id y)).const_sub (-a*x)).deriv using 1
    simp
  · simp [dz,U]
  · convert ((hx.mul (hasDerivAt_id x)).sub_const (a*y)).deriv using 1
    simp
  · convert ((hy.mul_const x).sub ((hasDerivAt_id y).const_mul a)).deriv using 1
    simp
  · simp [dz,V]
  · simp [dt,W]
  · simp [dx,W]
  · simp [dy,W]
  · convert ((hasDerivAt_id z).const_mul (2*a)).deriv using 1
    simp

theorem pressure_deriv (a b k ρ p t x y z : ℝ) (hb : 0 < b) :
    let c := B a b k t (x^2+y^2)
    dx (P a b k ρ p) t x y z = -ρ*((a^2-c^2)*x) ∧
    dy (P a b k ρ p) t x y z = -ρ*((a^2-c^2)*y) ∧
    dz (P a b k ρ p) t x y z = -ρ*(4*a^2*z) := by
  obtain ⟨hx,hy⟩ := planar_deriv a b k t x y hb
  have sx := ((((hasDerivAt_id x).pow 2).add_const (y^2)).const_mul (a^2)).div_const 2
  have sy := ((((hasDerivAt_id y).pow 2).const_add (x^2)).const_mul (a^2)).div_const 2
  refine ⟨?_,?_,?_⟩
  · convert ((((sx.add (hx.const_mul (k/2))).add_const (2*a^2*z^2)).const_mul ρ).const_sub p).deriv using 1
    dsimp [B,Bs]
    rw [div_pow]
    ring
  · convert ((((sy.add (hy.const_mul (k/2))).add_const (2*a^2*z^2)).const_mul ρ).const_sub p).deriv using 1
    dsimp [B,Bs]
    rw [div_pow]
    ring
  · have hz := (((hasDerivAt_id z).pow 2).const_mul (2*a^2)).const_add
      (a^2*(x^2+y^2)/2 + k/2*B a b k t (x^2+y^2))
    convert ((hz.const_mul ρ).const_sub p).deriv using 1
    dsimp
    ring

def Euler (a b k ρ p t x y z : ℝ) : Prop :=
  dx (U a b k) t x y z + dy (V a b k) t x y z + dz (W a) t x y z = 0 ∧
  ρ*M a b k (U a b k) t x y z = -dx (P a b k ρ p) t x y z ∧
  ρ*M a b k (V a b k) t x y z = -dy (P a b k ρ p) t x y z ∧
  ρ*M a b k (W a) t x y z = -dz (P a b k ρ p) t x y z

theorem euler (a b k ρ p t x y z : ℝ) (hb : 0 < b) : Euler a b k ρ p t x y z := by
  obtain ⟨ut,ux,uy,uz,vt,vx,vy,vz,wt,wx,wy,wz⟩ := velocity_deriv a b k t x y z hb
  obtain ⟨px,py,pz⟩ := pressure_deriv a b k ρ p t x y z hb
  have hs : 0 ≤ x^2+y^2 := by positivity
  have h := transport a b k t (x^2+y^2) hb hs
  obtain ⟨h₁,h₂⟩ := profile_deriv a b k t (x^2+y^2) hb hs
  rw [h₁.deriv,h₂.deriv] at h
  simp only [Euler,M,ut,ux,uy,uz,vt,vx,vy,vz,wt,wx,wy,wz,px,py,pz,sub_eq_iff_eq_add.mp h]
  unfold U V W
  exact ⟨by ring, by ring, by ring, by ring⟩

def curl (a b k t x y z : ℝ) := dx (V a b k) t x y z - dy (U a b k) t x y z

theorem curl_formula (a b k t x y z : ℝ) (hb : 0 < b) :
    curl a b k t x y z = 2*k*d a b t/(x^2+y^2+d a b t)^2 := by
  obtain ⟨_,_,uy,_,_,vx,_⟩ := velocity_deriv a b k t x y z hb
  have hn := (den_pos a b t (x^2+y^2) hb (by positivity)).ne'
  rw [curl,vx,uy]
  unfold Bs B
  field_simp
  ring

theorem axis_rotation (a b k t z : ℝ) (hb : 0 < b) (hk : k ≠ 0) :
    U a b k t 0 0 z = 0 ∧ V a b k t 0 0 z = 0 ∧
    curl a b k t 0 0 z = 2*k/d a b t ∧ curl a b k t 0 0 z ≠ 0 := by
  have hd : d a b t ≠ 0 := (mul_pos hb (Real.exp_pos _)).ne'
  refine ⟨by simp [U], by simp [V], ?_, ?_⟩
  · simp only [curl_formula a b k t 0 0 z hb, zero_pow (by decide : 2 ≠ 0), zero_add]
    field_simp
    ring
  · rw [curl_formula a b k t 0 0 z hb]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk) hd)
      (pow_ne_zero _ (den_pos a b t (0^2+0^2) hb (by norm_num)).ne')

def radial (a b k R t x y z : ℝ) :=
  (x*U a b k t x y z + y*V a b k t x y z)/R
def tangent (a b k R t x y z : ℝ) :=
  (-y*U a b k t x y z + x*V a b k t x y z)/R

theorem side_trace (a b k R t x y z : ℝ) (hR : 0 < R) (hs : x^2+y^2 = R^2) :
    radial a b k R t x y z = -a*R ∧
    tangent a b k R t x y z = k*R/(R^2+d a b t) := by
  unfold radial tangent U V
  have hn := hR.ne'
  constructor
  · rw [show x*(-a*x-B a b k t (x^2+y^2)*y)+y*(B a b k t (x^2+y^2)*x-a*y) =
        -a*(x^2+y^2) by ring, hs]
    field_simp
    ring
  · rw [show -y*(-a*x-B a b k t (x^2+y^2)*y)+x*(B a b k t (x^2+y^2)*x-a*y) =
        B a b k t (x^2+y^2)*(x^2+y^2) by ring, hs]
    rw [div_eq_iff hn]
    unfold B
    ring

def Initial (a b k ρ p x y z : ℝ) : Prop :=
  U a b k 0 x y z = -a*x-k*y/(x^2+y^2+b) ∧
  V a b k 0 x y z = k*x/(x^2+y^2+b)-a*y ∧
  W a 0 x y z = 2*a*z ∧
  P a b k ρ p 0 x y z = p-ρ*(a^2*(x^2+y^2)/2+k^2/(2*(x^2+y^2+b))+2*a^2*z^2)

theorem initial_data (a b k ρ p x y z : ℝ) : Initial a b k ρ p x y z := by
  unfold Initial
  rw [pressure_formula]
  simp only [U,V,W,B,d,mul_zero,Real.exp_zero,mul_one]
  exact ⟨by ring, by ring, trivial, trivial⟩

theorem limits (a b k R H t x y z : ℝ) (hb : 0 < b) :
    (U a b 0 t x y z = -a*x ∧ V a b 0 t x y z = -a*y ∧ curl a b 0 t x y z = 0) ∧
    (d 0 b t = b ∧ B 0 b k t (x^2+y^2) = k/(x^2+y^2+b) ∧
      radial 0 b k R t x y z = 0 ∧ W 0 t x y H = 0) ∧
    (0:ℝ)^2+0^2+d a 0 t = 0 := by
  rw [curl_formula a b 0 t x y z hb]
  simp [U,V,W,radial,B,d]
  left
  ring

def Cylinder (R H T t x y z : ℝ) : Prop :=
  x^2+y^2 ≤ R^2 ∧ 0 ≤ z ∧ z ≤ H ∧ 0 ≤ t ∧ t ≤ T

/-- B1–B5. All traces and the interior equations use identical fields.
The axis is included, with no division by the local radius. -/
theorem cylinder_certificate (a b k ρ p R H T : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) (hρ : 0 < ρ)
    (hR : 0 < R) (hH : 0 < H) (hT : 0 < T) :
    Cylinder R H T 0 0 0 0 ∧ Cylinder R H T T R 0 H ∧
    ρ*(-a*R) < 0 ∧ 0 < ρ*(2*a*H) ∧
    -a*R < 0 ∧ 0 < 2*a*H ∧
    (∀ t x y z : ℝ, Cylinder R H T t x y z →
      Smooth a b k ρ p (t,x,y,z) ∧ Euler a b k ρ p t x y z ∧
      curl a b k t x y z = 2*k*d a b t/(x^2+y^2+d a b t)^2 ∧
      curl a b k t x y z ≠ 0 ∧
      (x^2+y^2 = R^2 → radial a b k R t x y z = -a*R ∧
        tangent a b k R t x y z = k*R/(R^2+d a b t) ∧ tangent a b k R t x y z ≠ 0) ∧
      (z = H → W a t x y z = 2*a*H) ∧ (z = 0 → -W a t x y z = 0) ∧
      (t = 0 → Initial a b k ρ p x y z)) := by
  have hin := mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hR
  have hout : 0 < 2*a*H := by positivity
  refine ⟨⟨by simpa using sq_nonneg R, le_rfl, hH.le, le_rfl, hT.le⟩,
    ⟨by simp, hH.le, le_rfl, hT.le, le_rfl⟩, mul_neg_of_pos_of_neg hρ hin,
    mul_pos hρ hout, hin, hout, ?_⟩
  intro t x y z _
  have hc := curl_formula a b k t x y z hb
  refine ⟨smooth_fields a b k ρ p _ hb, euler a b k ρ p t x y z hb, hc, ?_, ?_,
    fun h => by rw [h]; rfl, fun h => by simp [h,W], fun _ => initial_data a b k ρ p x y z⟩
  · rw [hc]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk)
      (mul_pos hb (Real.exp_pos _)).ne')
      (pow_ne_zero _ (den_pos a b t (x^2+y^2) hb (by positivity)).ne')
  · intro hs
    obtain ⟨hr,ht⟩ := side_trace a b k R t x y z hR hs
    refine ⟨hr,ht,?_⟩
    rw [ht]
    exact div_ne_zero (mul_ne_zero hk hR.ne') (den_pos a b t (R^2) hb (sq_nonneg _)).ne'

end
end EnincaVortex.CoreAdmission
````
