# EnincaVortex/LatentFixed — source et preuves en Markdown

[Source Lean](LatentFixed.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `9f1d5013c895add61d2a734a2e55029a921a0f0170fc8a6cba6690640ff8737a`.
- Déclarations de ce fichier dans le catalogue : **18**.
- Recompilation et audit du projet terminés : `2026-12-17T23:57:18.664786+00:00`.

## Énoncés indexés

- `EnincaVortex.LatentFixed.kinetics`
- `EnincaVortex.LatentFixed.fractions`
- `EnincaVortex.LatentFixed.initial`
- `EnincaVortex.LatentFixed.thermal_domain`
- `EnincaVortex.LatentFixed.walls`
- `EnincaVortex.LatentFixed.profile`
- `EnincaVortex.LatentFixed.motion`
- `EnincaVortex.LatentFixed.square_offset`
- `EnincaVortex.LatentFixed.rigid`
- `EnincaVortex.LatentFixed.pair_rigidity`
- `EnincaVortex.LatentFixed.local_balance`
- `EnincaVortex.LatentFixed.annular_weight`
- `EnincaVortex.LatentFixed.transport`
- `EnincaVortex.LatentFixed.balance`
- `EnincaVortex.LatentFixed.degenerate`
- `EnincaVortex.LatentFixed.solution_profile`
- `EnincaVortex.LatentFixed.witness`
- `EnincaVortex.LatentFixed.certificate`

## Portée enregistrée

Solution explicite de la cinétique et valeur initiale, κ et t réels.

Bornes du liquide et de la vapeur, somme des fractions, signe du taux pour κ \> 0 et écart à la valeur initiale pour κ,t \> 0. κ,t ≥ 0.

Données initiales du témoin et égalités de température, pression et énergie pour tout κ,a.

Températures ≥ 3/2 et différence de pression pour κ ≥ 0 sur J × A.

Positions, vitesses normales et flux aux deux parois, différence de pression. Témoin pour tout κ,t.

Profil du témoin sur A pour tout t, dérivabilité, rayon positif, paroi intérieure, jacobien et moment.

Dérivées scalaires, conservation du moment, gradient de pression, accélérations cylindriques −a et 0, vorticité axiale 2. a \> 0, b,κ,t réels.

R dérivable sur A et R R′ = a. La différence R² − a² est constante sur A, sans condition de bord.

Un profil positif dérivable avec R R′ = a, R(1) = 1 et RV = a² donne R = V = a sur A.

Deux profils satisfaisant Profile sur A ont les mêmes rayons et vitesses tangentielles absolues à étiquette commune.

Flux nul et dérivée spatiale nulle du témoin, dérivées temporelles de T et E, écart local. Identité algébrique pour paramètres réels, interprétation seulement sur A.

Intégrale de a c sur \[1,2\] pour c réel constant.

Intégrabilité de a E, dérivée relative et variation de I\_b pour b et κ réels, t dans J. Application de EV-L175.

État énergétique initial commun, dérivées relatives, variations et écart des intégrales du témoin. κ réel, t dans J.

À κ nul, conversion nulle, mêmes températures et intégrales énergétiques pour t dans J.

Pour toute Solution de S2 avec données et parois P4, intégrer en temps la dérivée de RV pour retrouver Profile sur A à chaque t dans J.

Solution explicite pour b = 0 ou 1 et κ ≥ 0, avec données initiales, parois, équations du mouvement et bilan local sur J × A.

κ dans \[0,1\]. Deux solutions explicites, cinétique, rotation, bilans et écarts stricts de pression et énergie si κ,t \> 0 pour le témoin. Égalité des vitesses absolues pour toute paire de solutions sur J × A.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaVortex.LatentIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! EV-LAT001-P4. Internal source ev-source-lat001-fixed-v1, P1–P6.
Fixed slip walls, density one. The switch b is 0 for C and 1 for D.
Only the generic interval theorem EV-L175 is used from P3. -/
namespace EnincaVortex.LatentFixed
noncomputable section
open MeasureTheory Set

local notation "J" => Icc (0 : ℝ) (1/32)
local notation "A" => Icc (1 : ℝ) 2

def q (k t : ℝ) : ℝ := 3/4 - Real.exp (-k*t)/2
def rate (k t : ℝ) : ℝ := k*(3/4 - q k t)
def r (_t a : ℝ) : ℝ := a
def u (_t _a : ℝ) : ℝ := 0
def v (_t a : ℝ) : ℝ := a
def temp (b k t a : ℝ) : ℝ := 1 + a^2/2 + b*(q k t - 1/4)
def pressure := temp
def flux (b k t a : ℝ) : ℝ := r t a * pressure b k t a * u t a
def energy (b k t a : ℝ) : ℝ :=
  temp b k t a - q k t + (u t a ^ 2 + v t a ^ 2)/2
def total (b k t : ℝ) : ℝ := ∫ a in (1 : ℝ)..2, a * energy b k t a

theorem kinetics (k t : ℝ) :
    q k 0 = 1/4 ∧ HasDerivAt (q k) (rate k t) t := by
  constructor
  · norm_num [q]
  · unfold rate q
    convert ((((hasDerivAt_id t).const_mul (-k)).exp.div_const 2).const_sub
      (3/4 : ℝ)) using 1
    simp only [id_eq]
    ring

theorem fractions {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    1/4 ≤ q k t ∧ q k t < 3/4 ∧ 0 < 3/4 - q k t ∧
    3/4 - q k t ≤ 1/2 ∧ 1/4 + (3/4 - q k t) + q k t = 1 ∧
    (0 < k → 0 < rate k t) ∧ (0 < k → 0 < t → 1/4 < q k t) := by
  have he := Real.exp_pos (-k*t)
  have hl := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ht)
  unfold rate q
  refine ⟨by linarith, by linarith, by linarith, by linarith, by ring,
    fun h => mul_pos h (by linarith), ?_⟩
  intro h h'
  have := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos h) h')
  linarith

theorem initial (k a : ℝ) :
    r 0 a = a ∧ u 0 a = 0 ∧ v 0 a = a ∧ q k 0 = 1/4 ∧
    temp 0 k 0 a = 1 + a^2/2 ∧ temp 1 k 0 a = temp 0 k 0 a ∧
    pressure 1 k 0 a = pressure 0 k 0 a ∧ energy 1 k 0 a = energy 0 k 0 a := by
  simp [pressure, energy, temp, (kinetics k 0).1, r, u, v]

theorem thermal_domain {k t a : ℝ} (hk : 0 ≤ k) (ht : t ∈ J) (ha : a ∈ A) :
    3/2 ≤ temp 0 k t a ∧ 3/2 ≤ temp 1 k t a ∧
    pressure 1 k t a - pressure 0 k t a = q k t - 1/4 := by
  have h := (fractions hk ht.1).1
  unfold pressure temp
  refine ⟨?_, ?_, by ring⟩ <;> nlinarith [ha.1]

theorem walls (k t : ℝ) :
    ∀ a : ℝ, a = 1 ∨ a = 2 →
    r t a = a ∧ u t a = 0 ∧ flux 0 k t a = 0 ∧ flux 1 k t a = 0 ∧
    pressure 1 k t a - pressure 0 k t a = q k t - 1/4 := by
  intro a _
  simp [r, u, flux, pressure, temp]

/-- At fixed time. The derivative is taken on an extension through both endpoints. -/
def Profile (R V : ℝ → ℝ) : Prop :=
  R 1 = 1 ∧ ∀ a ∈ A, 0 < R a ∧ DifferentiableAt ℝ R a ∧
    R a * deriv R a = a ∧ R a * V a = a^2

theorem profile (t : ℝ) : Profile (r t) (v t) := by
  refine ⟨rfl, ?_⟩
  intro a ha
  have hd : HasDerivAt (r t) 1 a := hasDerivAt_id a
  exact ⟨by change 0 < a; linarith [ha.1], hd.differentiableAt,
    by rw [hd.deriv, mul_one]; rfl, (sq a).symm⟩

theorem motion (b k t a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun s => r s a) (u t a) t ∧
    HasDerivAt (fun s => u s a) 0 t ∧ HasDerivAt (fun s => v s a) 0 t ∧
    HasDerivAt (fun s => r s a * v s a) 0 t ∧
    HasDerivAt (pressure b k t) a a ∧
    deriv (fun s => u s a) t - v t a ^ 2 / r t a =
      -(r t a / a) * deriv (pressure b k t) a ∧
    deriv (fun s => u s a) t - v t a ^ 2 / r t a = -a ∧
    deriv (fun s => v s a) t + u t a * v t a / r t a = 0 ∧
    HasDerivAt (fun x => r t x * v t x) (2*a) a ∧
    deriv (fun x => r t x * v t x) a / (r t a * deriv (r t) a) = 2 := by
  have hp : HasDerivAt (pressure b k t) a a := by
    unfold pressure temp
    convert ((((hasDerivAt_id a).pow 2).div_const 2).const_add 1).add_const
      (b*(q k t - 1/4)) using 1
    simp only [id_eq]
    ring
  have hj : HasDerivAt (fun x => r t x * v t x) (2*a) a := by
    convert (hasDerivAt_id a).mul (hasDerivAt_id a) using 1
    simp only [id_eq]
    ring
  have hr : HasDerivAt (r t) 1 a := hasDerivAt_id a
  have hu : HasDerivAt (fun s => u s a) 0 t := hasDerivAt_const t 0
  have hv : HasDerivAt (fun s => v s a) 0 t := hasDerivAt_const t a
  refine ⟨hasDerivAt_const t a, hu, hv, hasDerivAt_const t (a*a), hp, ?_, ?_, ?_, hj, ?_⟩
  · rw [hu.deriv, hp.deriv]
    unfold r v
    field_simp
    ring
  · rw [hu.deriv]
    unfold r v
    field_simp
    ring
  · rw [hv.deriv]
    simp [u]
  · rw [hj.deriv, hr.deriv]
    unfold r
    field_simp

/-- No boundary value, angular momentum or sign assumption is needed here. -/
theorem square_offset (R : ℝ → ℝ)
    (hd : ∀ x ∈ A, DifferentiableAt ℝ R x)
    (hm : ∀ x ∈ A, R x * deriv R x = x) (a : ℝ) (ha : a ∈ A) :
    R a ^ 2 - a^2 = R 1 ^ 2 - 1^2 := by
  have hz : ∀ x ∈ uIcc (1 : ℝ) a,
      HasDerivAt (fun y => R y ^ 2 - y^2) 0 x := by
    rw [uIcc_of_le ha.1]
    intro x hx
    have h : x ∈ A := ⟨hx.1, hx.2.trans ha.2⟩
    convert ((hd x h).hasDerivAt.pow 2).sub ((hasDerivAt_id x).pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq]
    nlinarith [hm x h]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hz
    (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_zero] at hi
  exact sub_eq_zero.mp hi.symm

theorem rigid {R V : ℝ → ℝ} (h : Profile R V) (a : ℝ) (ha : a ∈ A) :
    R a = a ∧ V a = a := by
  have hs := square_offset R (fun x hx => (h.2 x hx).2.1)
    (fun x hx => (h.2 x hx).2.2.1) a ha
  rw [h.1] at hs
  have he : R a = a := by
    nlinarith [(h.2 a ha).1, ha.1]
  have hv := (h.2 a ha).2.2.2
  rw [he, sq] at hv
  exact ⟨he, mul_left_cancel₀ (by linarith [ha.1] : a ≠ 0) hv⟩

theorem pair_rigidity {RC VC RD VD : ℝ → ℝ}
    (hc : Profile RC VC) (hd : Profile RD VD) (a : ℝ) (ha : a ∈ A) :
    RC a = a ∧ RD a = a ∧ |VD a| = |VC a| := by
  obtain ⟨rc, vc⟩ := rigid hc a ha
  obtain ⟨rd, vd⟩ := rigid hd a ha
  exact ⟨rc, rd, by rw [vc, vd]⟩

theorem local_balance (b k t a : ℝ) :
    flux b k t a = 0 ∧ HasDerivAt (flux b k t) 0 a ∧
    HasDerivAt (fun s => temp b k s a) (b * rate k t) t ∧
    HasDerivAt (fun s => energy b k s a) ((b-1) * rate k t) t ∧
    deriv (fun s => energy b k s a) t =
      -(1/a) * deriv (flux b k t) a + (b-1) * rate k t ∧
    energy 1 k t a - energy 0 k t a = q k t - 1/4 := by
  have hf : HasDerivAt (flux b k t) 0 a := by
    unfold flux u
    simpa only [mul_zero] using (hasDerivAt_const a (0 : ℝ))
  have ht : HasDerivAt (fun s => temp b k s a) (b * rate k t) t :=
    (((kinetics k t).2.sub_const (1/4)).const_mul b).const_add (1 + a^2/2)
  have he : HasDerivAt (fun s => energy b k s a) ((b-1) * rate k t) t := by
    convert (ht.sub (kinetics k t).2).add_const ((0^2+a^2)/2) using 1
    ring
  refine ⟨by simp [flux, u], hf, ht, he, ?_, ?_⟩
  · rw [he.deriv, hf.deriv, mul_zero, zero_add]
  · unfold energy temp
    ring

theorem annular_weight (c : ℝ) :
    (∫ a in (1 : ℝ)..2, a * c) = (3/2)*c := by
  have hd : ∀ a ∈ uIcc (1 : ℝ) 2, HasDerivAt (fun x => x^2/2) a a := by
    intro a _
    convert ((hasDerivAt_id a).pow 2).div_const 2 using 1
    simp only [id_eq]
    ring
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
  norm_num

theorem transport (b k t : ℝ) (ht : t ∈ J) :
    IntervalIntegrable (fun a => a * energy b k t a) volume 1 2 ∧
    HasDerivWithinAt (total b k) (3/2*((b-1)*rate k t)) J t ∧
    total b k t - total b k 0 = 3/2*((b-1)*(q k t - 1/4)) := by
  have hf (s : ℝ) : Continuous (fun a => a * energy b k s a) := by
    unfold energy temp u v
    exact continuous_id.mul ((((continuous_const.add
      ((continuous_id.pow 2).div_const 2)).add continuous_const).sub continuous_const).add
      ((continuous_const.add (continuous_id.pow 2)).div_const 2))
  have hq : Continuous (q k) := continuous_iff_continuousAt.mpr
    (fun s => (kinetics k s).2.continuousAt)
  have hs : Continuous (rate k) := continuous_const.mul (continuous_const.sub hq)
  have hg : Continuous (fun x : ℝ × ℝ => x.2 * ((b-1) * rate k x.1)) :=
    continuous_snd.mul (continuous_const.mul (hs.comp continuous_fst))
  obtain ⟨hb, hd, _⟩ := LatentRotating.annular_transport
    (fun s a => a * energy b k s a) (fun s a => a * ((b-1) * rate k s))
    (fun s _ => (hf s).continuousOn) hg.continuousOn
    (fun s _ a _ => (local_balance b k s a).2.2.2.1.const_mul a) t ht
  refine ⟨(hf t).intervalIntegrable _ _, ?_, ?_⟩
  · rw [annular_weight] at hd
    exact hd
  · unfold total
    rw [hb]
    simp only [annular_weight]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := t) (f := q k) (f' := rate k)
      (fun s _ => (kinetics k s).2) (hs.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h,
      (kinetics k 0).1]

theorem balance (k t : ℝ) (ht : t ∈ J) :
    total 1 k 0 = total 0 k 0 ∧
    HasDerivWithinAt (total 1 k) 0 J t ∧
    HasDerivWithinAt (total 0 k) (-(3/2)*rate k t) J t ∧
    total 1 k t = total 1 k 0 ∧
    total 0 k t - total 0 k 0 = -(3/2)*(q k t - 1/4) ∧
    total 1 k t - total 0 k t = (3/2)*(q k t - 1/4) := by
  have hi : total 1 k 0 = total 0 k 0 := by
    unfold total
    apply intervalIntegral.integral_congr
    intro a _
    simp only [(initial k a).2.2.2.2.2.2.2]
  obtain ⟨_, hd, bd⟩ := transport 1 k t ht
  obtain ⟨_, hc, bc⟩ := transport 0 k t ht
  refine ⟨hi, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hd
  · convert hc using 1
    ring
  · linarith
  · linarith
  · linarith

theorem degenerate (t : ℝ) (ht : t ∈ J) :
    q 0 t = 1/4 ∧ rate 0 t = 0 ∧
    (∀ a, temp 1 0 t a = temp 0 0 t a) ∧ total 1 0 t = total 0 0 t := by
  have h : q 0 t = 1/4 := by norm_num [q]
  refine ⟨h, by simp [rate], fun a => by simp [temp, h], ?_⟩
  apply sub_eq_zero.mp
  rw [(balance 0 t ht).2.2.2.2.2, h, sub_self, mul_zero]

/-- S2 with pressure equal to temperature, liquid fraction q k and fixed walls.
The four fields are free arguments. Neither constant angular momentum
nor zero pressure work in the interior is imposed as a field value. -/
def Solution (b k : ℝ) (R U V T : ℝ → ℝ → ℝ) : Prop :=
  (∀ a ∈ A, R 0 a = a ∧ U 0 a = 0 ∧ V 0 a = a ∧ T 0 a = 1 + a^2/2) ∧
  ∀ t ∈ J, (∀ a ∈ A, 0 < R t a ∧ DifferentiableAt ℝ (R t) a ∧
      R t a * deriv (R t) a = a) ∧
    (∀ a : ℝ, a = 1 ∨ a = 2 → R t a = a ∧ U t a = 0) ∧
    ∀ a ∈ A, 0 < T t a ∧
      HasDerivAt (fun s => R s a) (U t a) t ∧
      HasDerivAt (fun s => R s a * V s a) 0 t ∧
      DifferentiableAt ℝ (T t) a ∧
      HasDerivAt (fun s => U s a)
        (V t a ^ 2 / R t a - (R t a / a) * deriv (T t) a) t ∧
      HasDerivAt (fun s => V s a) (-(U t a * V t a / R t a)) t ∧
      DifferentiableAt ℝ (fun x => R t x * T t x * U t x) a ∧
      HasDerivAt (fun s => T s a - q k s + (U s a ^ 2 + V s a ^ 2)/2)
        (-(1/a) * deriv (fun x => R t x * T t x * U t x) a + (b-1)*rate k t) t

theorem solution_profile {b k : ℝ} {R U V T : ℝ → ℝ → ℝ}
    (h : Solution b k R U V T) (t : ℝ) (ht : t ∈ J) : Profile (R t) (V t) := by
  refine ⟨((h.2 t ht).2.1 1 (Or.inl rfl)).1, ?_⟩
  intro a ha
  obtain ⟨hp, hd, hm⟩ := (h.2 t ht).1 a ha
  refine ⟨hp, hd, hm, ?_⟩
  have hj : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun y => R y a * V y a) 0 s := by
    rw [uIcc_of_le ht.1]
    intro s hs
    exact ((h.2 s ⟨hs.1, hs.2.trans ht.2⟩).2.2 a ha).2.2.1
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hj
    (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_zero, (h.1 a ha).1, (h.1 a ha).2.2.1] at hi
  rw [sq]
  exact sub_eq_zero.mp hi.symm

theorem witness (b k : ℝ) (hb : b = 0 ∨ b = 1) (hk : 0 ≤ k) :
    Solution b k r u v (temp b k) := by
  constructor
  · intro a _
    exact ⟨rfl, rfl, rfl, by simp [temp, (kinetics k 0).1]⟩
  intro t ht
  refine ⟨?_, fun a h => ⟨(walls k t a h).1, (walls k t a h).2.1⟩, ?_⟩
  · intro a ha
    obtain ⟨h, hd, hm, _⟩ := (profile t).2 a ha
    exact ⟨h, hd, hm⟩
  intro a ha
  obtain ⟨hr, hu, hv, hj, hp, hrad, _, htan, _⟩ :=
    motion b k t a (lt_of_lt_of_le zero_lt_one ha.1)
  have he := local_balance b k t a
  refine ⟨?_, hr, hj, hp.differentiableAt, ?_, ?_, he.2.1.differentiableAt, ?_⟩
  · rcases hb with h | h
    · rw [h]
      linarith [(thermal_domain hk ht ha).1]
    · rw [h]
      linarith [(thermal_domain hk ht ha).2.1]
  · rw [hu.deriv] at hrad
    unfold pressure at hrad
    convert hu using 1
    linarith
  · rw [hv.deriv] at htan
    convert hv using 1
    linarith

  · change HasDerivAt (fun s => energy b k s a)
      (-(1/a) * deriv (flux b k t) a + (b-1)*rate k t) t
    rw [he.2.1.deriv, mul_zero, zero_add]
    exact he.2.2.2.1

/-- Two explicit solutions and an observable quantified over arbitrary solutions.
The wall pressures can differ although the imposed wall positions do not. -/
theorem certificate (k : ℝ) (hk : k ∈ Icc (0 : ℝ) 1) :
    Solution 0 k r u v (temp 0 k) ∧ Solution 1 k r u v (temp 1 k) ∧
    q k 0 = 1/4 ∧
    ∀ t ∈ J, HasDerivAt (q k) (k*(3/4 - q k t)) t ∧
      HasDerivWithinAt (total 1 k) 0 J t ∧
      HasDerivWithinAt (total 0 k) (-(3/2)*rate k t) J t ∧
      total 1 k t - total 0 k t = (3/2)*(q k t - 1/4) ∧
      (0 < k → 0 < t → total 0 k t < total 1 k t ∧
        ∀ a ∈ A, pressure 0 k t a < pressure 1 k t a) ∧
      (∀ a ∈ A, deriv (fun x => r t x * v t x) a /
        (r t a * deriv (r t) a) = 2) ∧
      ∀ RC UC VC TC RD UD VD TD,
        Solution 0 k RC UC VC TC → Solution 1 k RD UD VD TD →
        ∀ a ∈ A, |VD t a| = |VC t a| := by
  refine ⟨witness 0 k (Or.inl rfl) hk.1, witness 1 k (Or.inr rfl) hk.1,
    (kinetics k 0).1, ?_⟩
  intro t ht
  obtain ⟨_, hd, hc, _, _, he⟩ := balance k t ht
  refine ⟨(kinetics k t).2, hd, hc, he, ?_, ?_, ?_⟩
  · intro hk' ht'
    have hq := (fractions hk.1 ht.1).2.2.2.2.2.2 hk' ht'
    refine ⟨by linarith, ?_⟩
    intro a ha
    linarith [(thermal_domain hk.1 ht ha).2.2]
  · intro a ha
    exact (motion 0 k t a (lt_of_lt_of_le zero_lt_one ha.1)).2.2.2.2.2.2.2.2.2
  · intro RC UC VC TC RD UD VD TD hC hD a ha
    exact (pair_rigidity (solution_profile hC t ht) (solution_profile hD t ht) a ha).2.2

end
end EnincaVortex.LatentFixed
````
