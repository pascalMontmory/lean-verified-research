# EnincaVortex/CorePath — source et preuves en Markdown

[Source Lean](CorePath.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `058b7d0b4131056c1608de081c06bb0e69c17626f0348e56697eb8b671d44ce6`.
- Déclarations de ce fichier dans le catalogue : **25**.
- Recompilation et audit du projet terminés : `2026-12-17T23:57:18.664786+00:00`.

## Énoncés indexés

- `EnincaVortex.CorePath.terminal`
- `EnincaVortex.CorePath.radius`
- `EnincaVortex.CorePath.profile`
- `EnincaVortex.CorePath.angular_rate`
- `EnincaVortex.CorePath.motion`
- `EnincaVortex.CorePath.zero_final`
- `EnincaVortex.CorePath.norm_rate`
- `EnincaVortex.CorePath.unique_track`
- `EnincaVortex.CorePath.unique_from_top`
- `EnincaVortex.CorePath.shrink`
- `EnincaVortex.CorePath.segment`
- `EnincaVortex.CorePath.initial_iff`
- `EnincaVortex.CorePath.corner`
- `EnincaVortex.CorePath.lateral`
- `EnincaVortex.CorePath.rim`
- `EnincaVortex.CorePath.before_top`
- `EnincaVortex.CorePath.moment_formula`
- `EnincaVortex.CorePath.conserved`
- `EnincaVortex.CorePath.origin_value`
- `EnincaVortex.CorePath.axis`
- `EnincaVortex.CorePath.off_axis`
- `EnincaVortex.CorePath.polar_transport`
- `EnincaVortex.CorePath.zero_radius`
- `EnincaVortex.CorePath.passage`
- `EnincaVortex.CorePath.provenance`

## Portée enregistrée

X(t)=x, Y(t)=y, Z(t)=H. Réels, égalité algébrique avec les opérations totales de Lean.

X²+Y²=s exp(2a(t−u)). Réels, égalité algébrique avec les opérations totales de Lean.

B(u,S(u))=B(t,s) exp(2a(u−t)). Réels, égalité algébrique avec les opérations totales de Lean.

θ′(u)=B(u,S(u)). a\>0, s réel. Lecture classique pour d₀\>0 et s≥0.

Les trois dérivées cartésiennes vérifient Tracks au temps u. a\>0. Lecture classique pour d₀\>0.

F(u)=0 par facteur intégrant. u∈\[v,t\], F(t)=0, F′=cF sur \[v,t\], c réel constant.

(f²+g²)′=−2a(f²+g²) au point u. Tracks au point u.

Égalité des trois coordonnées en u. u∈\[v,t\], deux triplets Tracks sur \[v,t\], égaux en t.

Identification avec X,Y,Z en u. a\>0, u∈\[v,t\], Tracks sur \[v,t\], valeur terminale (x,y,H).

S strictement décroissant sur ℝ. a\>0, s\>0.

Appartenance au cylindre, Z\>0 et Z=H exp(−2a(t−u)). a,H\>0, 0≤v≤u≤t≤T, S(v)≤R².

Critère nécessaire et suffisant q≤R² pour le segment initial avec Z\>0. a,H\>0, 0≤t≤T.

τ=0 et S(u)=R² exactement pour u=0. a,R\>0, q=R².

q\>R² équivaut à s\>0, 0\<τ≤t, contact unique en τ et S(u)≤R² exactement pour τ≤u. a,R\>0 et s≤R².

q\>R² et τ=t au bord supérieur. a,R,t\>0, s=R².

0\<Z(u)\<H. a,H\>0 et u\<t.

xV−yU=s B(t,s). Réels, égalité algébrique avec les opérations totales de Lean.

Moment cartésien de la courbe au temps u égal au moment terminal. Réels, égalité algébrique avec les opérations totales de Lean.

Moment terminal égal à qK/(q+d(u)). S(u)=q. Lecture classique pour d₀\>0.

X=Y=0, moment nul et vorticité axiale non nulle. x=y=0, d₀\>0, K≠0.

S(u)\>0 et moment non nul. s\>0, d₀\>0, K≠0.

r=√S\>0 et r fois la composante tangentielle est le moment terminal. s\>0. Lecture classique pour d₀\>0.

s=0 si et seulement si x=y=0. x,y réels.

Sur \[v,t\], cylindre, Z\>0, Euler, vorticité non nulle, dérivées de trajectoire et conservation. a,d₀,ρ,R,H,T\>0, K≠0, 0≤v, t≤T, S(v)≤R². Segment non vide si v≤t.

Classification du disque, données initiales ou entrée latérale, moment à la source et Passage. a,d₀,ρ,R,H,T\>0, K≠0, p₀ réel, 0≤t≤T, s=x²+y²≤R². Euler sec incompressible sans viscosité ni force, sol glissant.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaVortex.CoreAdmission
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! EV-DRY002-C. Internal derivation ev-source-dry002-path-v1 from
ev-source-dry002-core-v1 B1–B5 and ev-source-ev005-baroclinic-v1 S1, S3.
The parameter u increases in physical time, with data specified at t. -/
namespace EnincaVortex.CorePath
open CoreAdmission Real
noncomputable section

def scale (a t u : ℝ) := exp (a*(t-u))
def radiusSq (a t s u : ℝ) := s * exp (2*a*(t-u))
def angle (a b k t s u : ℝ) := B a b k t s * (exp (2*a*(u-t)) - 1) / (2*a)
def X (a b k t x y u : ℝ) :=
  let θ := angle a b k t (x^2+y^2) u
  scale a t u * (cos θ * x - sin θ * y)
def Y (a b k t x y u : ℝ) :=
  let θ := angle a b k t (x^2+y^2) u
  scale a t u * (sin θ * x + cos θ * y)
def Z (a H t u : ℝ) := H * exp (2*a*(u-t))
def Tracks (a b k : ℝ) (f g h : ℝ → ℝ) (u : ℝ) : Prop :=
  HasDerivAt f (U a b k u (f u) (g u) (h u)) u ∧
  HasDerivAt g (V a b k u (f u) (g u) (h u)) u ∧
  HasDerivAt h (W a u (f u) (g u) (h u)) u

variable (a b k H t x y u : ℝ)

theorem terminal :
    X a b k t x y t = x ∧ Y a b k t x y t = y ∧ Z a H t t = H := by
  simp [X, Y, Z, scale, angle]

theorem radius :
    X a b k t x y u ^ 2 + Y a b k t x y u ^ 2 = radiusSq a t (x^2+y^2) u := by
  let θ := angle a b k t (x^2+y^2) u
  have he : exp (2*a*(t-u)) = scale a t u ^ 2 := by
    rw [show 2*a*(t-u) = a*(t-u)+a*(t-u) by ring, exp_add, sq]
    rfl
  unfold radiusSq
  rw [he]
  calc
    _ = (x^2+y^2) * scale a t u ^ 2 * (sin θ ^ 2 + cos θ ^ 2) := by
      dsimp [X, Y, θ]
      ring
    _ = _ := by rw [sin_sq_add_cos_sq, mul_one]

theorem profile (s : ℝ) :
    B a b k u (radiusSq a t s u) = B a b k t s * exp (2*a*(u-t)) := by
  have hd : d a b u = d a b t * exp (2*a*(t-u)) := by
    unfold d
    rw [mul_assoc b, ← exp_add, show -2*a*t+2*a*(t-u) = -2*a*u by ring]
  unfold B radiusSq
  rw [hd, ← add_mul, show 2*a*(u-t) = -(2*a*(t-u)) by ring, exp_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem angular_rate (s : ℝ) (ha : 0 < a) :
    HasDerivAt (angle a b k t s) (B a b k u (radiusSq a t s u)) u := by
  rw [profile]
  convert (((((hasDerivAt_id u).sub_const t).const_mul (2*a)).exp.sub_const 1).const_mul
    (B a b k t s)).div_const (2*a) using 1
  dsimp
  field_simp
  ring

theorem motion (ha : 0 < a) :
    Tracks a b k (X a b k t x y) (Y a b k t x y) (Z a H t) u := by
  have he : HasDerivAt (scale a t) (-a * scale a t u) u := by
    convert (((hasDerivAt_id u).const_sub t).const_mul a).exp using 1
    dsimp [scale]
    ring
  have hr := angular_rate a b k t u (x^2+y^2) ha
  unfold Tracks U V W
  rw [radius]
  refine ⟨?_, ?_, ?_⟩
  · convert he.mul ((hr.cos.mul_const x).sub (hr.sin.mul_const y)) using 1
    dsimp [X, Y]
    ring
  · convert he.mul ((hr.sin.mul_const x).add (hr.cos.mul_const y)) using 1
    dsimp [X, Y]
    ring
  · convert ((((hasDerivAt_id u).sub_const t).const_mul (2*a)).exp.const_mul H) using 1
    dsimp [Z]
    ring

def entry (a R t s : ℝ) := t - log (R^2/s)/(2*a)

theorem shrink (s : ℝ) (ha : 0 < a) (hs : 0 < s) :
    StrictAnti (radiusSq a t s) := by
  intro v w hvw
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hvw t) (by positivity))) hs

theorem segment (R T v : ℝ) (ha : 0 < a) (hH : 0 < H) (hv : 0 ≤ v)
    (ht : t ≤ T) (hr : radiusSq a t (x^2+y^2) v ≤ R^2) (hu : u ∈ Set.Icc v t) :
    Cylinder R H T u (X a b k t x y u) (Y a b k t x y u) (Z a H t u) ∧
    0 < Z a H t u ∧ Z a H t u = H * exp (-(2*a*(t-u))) := by
  have hz : 0 < Z a H t u := mul_pos hH (exp_pos _)
  refine ⟨⟨?_, hz.le, ?_, hv.trans hu.1, hu.2.trans ht⟩, hz, ?_⟩
  · rw [radius]
    exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hu.1 t) (by positivity)))
      (by positivity : 0 ≤ x^2+y^2)) hr
  · have he : exp (2*a*(u-t)) ≤ 1 := by
      rw [← exp_zero, exp_le_exp]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hu.2)
    exact mul_le_of_le_one_right hH.le he
  · unfold Z
    rw [show 2*a*(u-t) = -(2*a*(t-u)) by ring]

theorem initial_iff (R T : ℝ) (ha : 0 < a) (hH : 0 < H) (ht : 0 ≤ t) (hT : t ≤ T) :
    (∀ v ∈ Set.Icc 0 t, Cylinder R H T v (X a b k t x y v) (Y a b k t x y v)
      (Z a H t v) ∧ 0 < Z a H t v) ↔ (x^2+y^2)*exp (2*a*t) ≤ R^2 := by
  constructor
  · intro h
    have hr := (h 0 ⟨le_rfl, ht⟩).1.1
    rwa [radius, radiusSq, sub_zero] at hr
  · intro hr v hv
    obtain ⟨hc,hz,_⟩ := segment a b k H t x y v R T 0 ha hH le_rfl hT
      (by simpa only [radiusSq, sub_zero] using hr) hv
    exact ⟨hc,hz⟩

theorem corner (R s : ℝ) (ha : 0 < a) (hR : 0 < R)
    (he : s * exp (2*a*t) = R^2) :
    entry a R t s = 0 ∧ ∀ v, radiusSq a t s v = R^2 ↔ v = 0 := by
  have hs : 0 < s := pos_of_mul_pos_left (he.symm ▸ (sq_pos_of_pos hR) :
    0 < s * exp (2*a*t)) (exp_pos _).le
  have h0 : radiusSq a t s 0 = R^2 := by simpa [radiusSq] using he
  constructor
  · have hq : R^2/s = exp (2*a*t) := (div_eq_iff hs.ne').mpr (by rw [mul_comm, he])
    rw [entry, hq, log_exp, mul_div_cancel_left₀ _ (by positivity), sub_self]
  · intro v
    rw [← h0, (shrink a t s ha hs).injective.eq_iff]

theorem lateral (R s : ℝ) (ha : 0 < a) (hR : 0 < R) (hsR : s ≤ R^2) :
    R^2 < s * exp (2*a*t) ↔
      0 < s ∧ 0 < entry a R t s ∧ entry a R t s ≤ t ∧
      (∀ v, radiusSq a t s v = R^2 ↔ v = entry a R t s) ∧
      (∀ v, radiusSq a t s v ≤ R^2 ↔ entry a R t s ≤ v) := by
  constructor
  · intro he
    have hs := pos_of_mul_pos_left (lt_trans (sq_pos_of_pos hR) he) (exp_pos _).le
    have hp : 0 < 2*a := by positivity
    have hq : 0 < R^2/s := by positivity
    have hh : radiusSq a t s (entry a R t s) = R^2 := by
      rw [radiusSq, entry, sub_sub_cancel, mul_div_cancel₀ _ hp.ne', exp_log hq,
        mul_div_cancel₀ _ hs.ne']
    have hm := shrink a t s ha hs
    refine ⟨hs, ?_, ?_, ?_, ?_⟩
    · apply hm.lt_iff_lt.mp
      rw [hh, radiusSq, sub_zero]
      exact he
    · exact sub_le_self _ (div_nonneg (log_nonneg ((one_le_div hs).mpr hsR)) hp.le)
    · intro v
      exact ⟨fun h => hm.injective (h.trans hh.symm), fun h => h.symm ▸ hh⟩
    · intro v
      constructor
      · intro h
        exact hm.le_iff_le.mp (h.trans hh.ge)
      · intro h
        exact (hm.antitone h).trans hh.le
  · rintro ⟨hs, hp, _, h, _⟩
    have hh := (h _).mpr rfl
    have hlt := shrink a t s ha hs hp
    rw [hh, radiusSq, sub_zero] at hlt
    exact hlt


def moment (a b k t x y z : ℝ) :=
  x * V a b k t x y z - y * U a b k t x y z

theorem moment_formula (z : ℝ) :
    moment a b k t x y z = (x^2+y^2) * B a b k t (x^2+y^2) := by
  unfold moment U V
  ring

theorem conserved :
    moment a b k u (X a b k t x y u) (Y a b k t x y u) (Z a H t u) =
      moment a b k t x y H := by
  rw [moment_formula, moment_formula, radius, profile, radiusSq]
  have he : exp (2*a*(t-u)) * exp (2*a*(u-t)) = 1 := by
    rw [← exp_add, show 2*a*(t-u)+2*a*(u-t) = 0 by ring, exp_zero]
  calc
    _ = (x^2+y^2) * B a b k t (x^2+y^2) * (exp (2*a*(t-u)) * exp (2*a*(u-t))) := by ring
    _ = _ := by rw [he, mul_one]

theorem origin_value (q : ℝ) (hq : radiusSq a t (x^2+y^2) u = q) :
    moment a b k t x y H = q * k / (q + d a b u) := by
  rw [← conserved a b k H t x y u, moment_formula, radius, hq, B, mul_div_assoc]

theorem axis (hb : 0 < b) (hk : k ≠ 0) :
    X a b k t 0 0 u = 0 ∧ Y a b k t 0 0 u = 0 ∧
    moment a b k u 0 0 (Z a H t u) = 0 ∧
    curl a b k u 0 0 (Z a H t u) ≠ 0 := by
  exact ⟨by simp [X], by simp [Y], by simp [moment],
    (axis_rotation a b k u (Z a H t u) hb hk).2.2.2⟩

theorem off_axis (hb : 0 < b) (hk : k ≠ 0) (hs : 0 < x^2+y^2) :
    0 < X a b k t x y u ^ 2 + Y a b k t x y u ^ 2 ∧
    moment a b k u (X a b k t x y u) (Y a b k t x y u) (Z a H t u) ≠ 0 := by
  rw [radius, conserved, moment_formula]
  exact ⟨mul_pos hs (exp_pos _), mul_ne_zero hs.ne'
    (div_ne_zero hk (den_pos a b t _ hb hs.le).ne')⟩


/-- Integrating factor for differences of scalar solutions on a closed segment. -/
theorem zero_final (v c : ℝ) (f : ℝ → ℝ) (hu : u ∈ Set.Icc v t) (ht : f t = 0)
    (hf : ∀ w ∈ Set.Icc v t, HasDerivAt f (c * f w) w) : f u = 0 := by
  let F := fun w => exp (-c*w) * f w
  have hd : ∀ w ∈ Set.Icc v t, HasDerivAt F 0 w := by
    intro w hw
    convert (((hasDerivAt_id w).const_mul (-c)).exp.mul (hf w hw)) using 1
    dsimp
    ring
  have he := constant_of_has_deriv_right_zero (f := F) (a := v) (b := t)
    (fun w hw => (hd w hw).continuousAt.continuousWithinAt)
    (fun w hw => (hd w ⟨hw.1,hw.2.le⟩).hasDerivWithinAt)
  have heq := (he u hu).trans (he t ⟨hu.1.trans hu.2,le_rfl⟩).symm
  simpa [F, ht, (exp_pos _).ne'] using heq

theorem norm_rate (f g h : ℝ → ℝ) (hd : Tracks a b k f g h u) :
    HasDerivAt (fun w => f w ^ 2 + g w ^ 2) (-2*a*(f u ^ 2 + g u ^ 2)) u := by
  convert (hd.1.pow 2).add (hd.2.1.pow 2) using 1
  dsimp [U, V]
  ring

/-- Uniqueness for the specified velocity, without imposing boundary values
on any intermediate particle location. -/
theorem unique_track (v : ℝ) (f g h F G J : ℝ → ℝ)
    (hu : u ∈ Set.Icc v t)
    (hf : ∀ w ∈ Set.Icc v t, Tracks a b k f g h w)
    (hF : ∀ w ∈ Set.Icc v t, Tracks a b k F G J w)
    (hx : f t = F t) (hy : g t = G t) (hz : h t = J t) :
    f u = F u ∧ g u = G u ∧ h u = J u := by
  have hr : ∀ w ∈ Set.Icc v t, f w ^ 2 + g w ^ 2 = F w ^ 2 + G w ^ 2 := by
    intro w hw
    apply sub_eq_zero.mp
    apply zero_final t w v (-2*a) (fun r => f r ^ 2 + g r ^ 2 - (F r ^ 2 + G r ^ 2))
      hw (by simp [hx, hy])
    intro r hr
    rw [mul_sub]
    exact (norm_rate a b k r f g h (hf r hr)).sub (norm_rate a b k r F G J (hF r hr))
  have hd : (f u - F u)^2 + (g u - G u)^2 = 0 := by
    apply zero_final t u v (-2*a) (fun r => (f r - F r)^2 + (g r - G r)^2)
      hu (by simp [hx, hy])
    intro r hr'
    convert (((hf r hr').1.sub (hF r hr').1).pow 2).add
      (((hf r hr').2.1.sub (hF r hr').2.1).pow 2) using 1
    dsimp [U, V]
    rw [hr r hr']
    ring
  have h1 : (f u - F u)^2 = 0 := by linarith [sq_nonneg (f u - F u), sq_nonneg (g u - G u)]
  have h2 : (g u - G u)^2 = 0 := by linarith
  refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2), ?_⟩
  apply sub_eq_zero.mp
  apply zero_final t u v (2*a) (fun r => h r - J r) hu (by simp [hz])
  intro r hr'
  rw [mul_sub]
  exact (hf r hr').2.2.sub (hF r hr').2.2


/-- The material segment from time v to the top disk. -/
def Passage (a b k ρ p R H T t x y v : ℝ) : Prop :=
  ∀ u ∈ Set.Icc v t,
    let f := X a b k t x y
    let g := Y a b k t x y
    let h := Z a H t
    Cylinder R H T u (f u) (g u) (h u) ∧ 0 < h u ∧
    Euler a b k ρ p u (f u) (g u) (h u) ∧ curl a b k u (f u) (g u) (h u) ≠ 0 ∧
    Tracks a b k f g h u ∧ moment a b k u (f u) (g u) (h u) = moment a b k t x y H

theorem passage (ρ p R T v : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0)
    (hρ : 0 < ρ) (hR : 0 < R) (hH : 0 < H) (hT : 0 < T) (ht : t ≤ T)
    (hv : 0 ≤ v) (hr : radiusSq a t (x^2+y^2) v ≤ R^2) :
    Passage a b k ρ p R H T t x y v := by
  intro w hw
  obtain ⟨hc, hz, _⟩ := segment a b k H t x y w R T v ha hH hv ht hr hw
  have he := (cylinder_certificate a b k ρ p R H T ha hb hk hρ hR hH hT).2.2.2.2.2.2
    w _ _ _ hc
  exact ⟨hc,hz,he.2.1,he.2.2.2.1,motion a b k H t x y w ha,conserved a b k H t x y w⟩

/-- At time zero equality is assigned to the initial data. At the outer
rim and positive time the lateral segment can have zero duration. -/
theorem provenance (ρ p R T : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0)
    (hρ : 0 < ρ) (hR : 0 < R) (hH : 0 < H) (hT : 0 < T)
    (ht : 0 ≤ t) (htT : t ≤ T) (hs : x^2+y^2 ≤ R^2) :
    let f := X a b k t x y
    let g := Y a b k t x y
    let h := Z a H t
    let s := x^2+y^2
    let q := s * exp (2*a*t)
    let τ := entry a R t s
    (q ≤ R^2 ∧ Passage a b k ρ p R H T t x y 0 ∧
      Cylinder R H T 0 (f 0) (g 0) (h 0) ∧
      Initial a b k ρ p (f 0) (g 0) (h 0) ∧
      moment a b k t x y H = q*k/(q+b) ∧
      (∀ w, 0 < w → f w ^ 2 + g w ^ 2 < R^2) ∧
      (q = R^2 → τ = 0 ∧ f 0 ^ 2 + g 0 ^ 2 = R^2)) ∨
    (R^2 < q ∧ 0 < τ ∧ τ ≤ t ∧ Passage a b k ρ p R H T t x y τ ∧
      (∀ w, f w ^ 2 + g w ^ 2 = R^2 ↔ w = τ) ∧
      (∀ w, f w ^ 2 + g w ^ 2 ≤ R^2 ↔ τ ≤ w) ∧
      radial a b k R τ (f τ) (g τ) (h τ) = -a*R ∧ -a*R < 0 ∧
      moment a b k t x y H = R^2*k/(R^2+d a b τ)) := by
  let s := x^2+y^2
  let q := s * exp (2*a*t)
  have h0 : radiusSq a t s 0 = q := by simp [radiusSq, q]
  have hp := passage a b k H t x y ρ p R T
  rcases le_or_lt q (R^2) with hq | hq
  · left
    refine ⟨hq, hp 0 ha hb hk hρ hR hH hT htT le_rfl (h0.le.trans hq),
      (segment a b k H t x y 0 R T 0 ha hH le_rfl htT (h0.le.trans hq) ⟨le_rfl,ht⟩).1,
      initial_data _ _ _ _ _ _ _ _, ?_, ?_, ?_⟩
    · simpa only [d, mul_zero, exp_zero, mul_one] using origin_value a b k H t x y 0 q h0
    · intro w hw
      rw [radius]
      have hsn : 0 ≤ s := add_nonneg (sq_nonneg x) (sq_nonneg y)
      rcases hsn.eq_or_lt with he | he
      · change radiusSq a t s w < R^2
        rw [← he, radiusSq, zero_mul]
        exact sq_pos_of_pos hR
      · exact lt_of_lt_of_le (shrink a t s ha he hw) (h0.le.trans hq)
    · intro he
      exact ⟨(corner a t R s ha hR he).1, (radius a b k t x y 0).trans (h0.trans he)⟩
  · right
    let τ := entry a R t s
    obtain ⟨_, hτ, hτt, he, hi⟩ := (lateral a t R s ha hR hs).mp hq
    have hr : radiusSq a t s τ = R^2 := (he τ).mpr rfl
    have hside := side_trace a b k R τ _ _ (Z a H t τ) hR ((radius a b k t x y τ).trans hr)
    refine ⟨hq,hτ,hτt,hp τ ha hb hk hρ hR hH hT htT hτ.le hr.le,?_,?_,hside.1,
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hR,origin_value a b k H t x y τ (R^2) hr⟩
    · intro w
      rw [radius]
      exact he w
    · intro w
      rw [radius]
      exact hi w


theorem rim (R : ℝ) (ha : 0 < a) (hR : 0 < R) (ht : 0 < t) :
    R^2 < R^2 * exp (2*a*t) ∧ entry a R t (R^2) = t := by
  constructor
  · exact lt_mul_of_one_lt_right (sq_pos_of_pos hR) (one_lt_exp_iff.mpr (by positivity))
  · simp [entry, (sq_pos_of_pos hR).ne']

/-- EV-E016 away from the axis, with the instantaneous positive radius. -/
theorem polar_transport (hs : 0 < x^2+y^2) :
    let f := X a b k t x y u
    let g := Y a b k t x y u
    let r := √(f^2+g^2)
    0 < r ∧ r * tangent a b k r u f g (Z a H t u) = moment a b k t x y H := by
  have hr : 0 < √(X a b k t x y u ^ 2 + Y a b k t x y u ^ 2) := by
    rw [radius]
    exact Real.sqrt_pos.2 (mul_pos hs (exp_pos _))
  refine ⟨hr, ?_⟩
  rw [← conserved a b k H t x y u]
  unfold tangent moment
  rw [mul_div_cancel₀ _ hr.ne']
  ring

theorem unique_from_top (v : ℝ) (f g h : ℝ → ℝ) (ha : 0 < a)
    (hu : u ∈ Set.Icc v t) (hd : ∀ w ∈ Set.Icc v t, Tracks a b k f g h w)
    (hx : f t = x) (hy : g t = y) (hz : h t = H) :
    f u = X a b k t x y u ∧ g u = Y a b k t x y u ∧ h u = Z a H t u := by
  obtain ⟨h1,h2,h3⟩ := terminal a b k H t x y
  exact unique_track a b k t u v f g h _ _ _ hu hd
    (fun w _ => motion a b k H t x y w ha)
    (hx.trans h1.symm) (hy.trans h2.symm) (hz.trans h3.symm)


theorem before_top (ha : 0 < a) (hH : 0 < H) (hu : u < t) :
    0 < Z a H t u ∧ Z a H t u < H := by
  refine ⟨mul_pos hH (exp_pos _), mul_lt_of_lt_one_right hH ?_⟩
  rw [← exp_zero, exp_lt_exp]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hu)

theorem zero_radius : x^2+y^2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro he
    have hx : x^2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
    have hy : y^2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

end
end EnincaVortex.CorePath
````
