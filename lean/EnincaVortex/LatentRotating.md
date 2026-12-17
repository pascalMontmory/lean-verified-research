# EnincaVortex/LatentRotating — source et preuves en Markdown

[Source Lean](LatentRotating.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `757c21c32d554bf861f6531c6b239f69d0d691d1ea7b27a018691094367dc489`.
- Déclarations de ce fichier dans le catalogue : **11**.
- Recompilation et audit du projet terminés : `2026-12-17T23:57:18.664786+00:00`.

## Énoncés indexés

- `EnincaVortex.LatentRotating.radius_domain`
- `EnincaVortex.LatentRotating.radius_derivatives`
- `EnincaVortex.LatentRotating.velocity_derivatives`
- `EnincaVortex.LatentRotating.temperature_derivatives`
- `EnincaVortex.LatentRotating.coupled_D`
- `EnincaVortex.LatentRotating.coupled_C`
- `EnincaVortex.LatentRotating.common_initial_data`
- `EnincaVortex.LatentRotating.strict_material_speed_comparison`
- `EnincaVortex.LatentRotating.material_rotation_and_species`
- `EnincaVortex.LatentRotating.material_boundary_accounting`
- `EnincaVortex.LatentRotating.bounded_thermodynamic_domain`

## Portée enregistrée

Positive radius and exact square on a\>0,t\>=0; no axis limit.

Actual temporal and material radial derivatives, without assuming motion equations.

Dérivées temporelles matérielles des composantes radiale et azimutale de la vitesse à étiquette fixée

Actual temperature time derivative equals prescribed phase rate; material gradient is calculated.

Same D witness satisfies radial motion, Jacobian, radial and azimuthal momentum, angular momentum, phase and local total energy with pressure flux.

Constant radius and tangential speed have zero time derivative. Radial pressure balance and energy loss at the shared conversion rate hold for a\>0, t\>=0. Positivity of 1/a is separate.

C and D have common initial radius, radial/tangential velocity, temperature/pressure and phase.

For a\>0,t\>0 the D radius is larger and its absolute tangential material speed is strictly smaller than C, without assuming that ordering.

Actual zero derivative of angular momentum, vapour source opposite to condensate source, normalized species.

Exact pressure flux, vanishing radial mass-flux derivative, constant material annular area and both boundary velocities.

On 1\<=a\<=2,0\<=t\<=1/32: strictly positive conversion, 1/4\<=q\<=1/2, and both temperatures at least 3/2.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! EV-LAT001-P2, ev-source-lat001-rotating-v1, S1-S5.
Synthetic material annulus, rho=R=cv=L=1, e=T-q. Manufactured phase source.
No empirical kinetics or identical imposed spatial boundary data. -/
namespace EnincaVortex.LatentRotating
noncomputable section

def radius (t a : ℝ) : ℝ := Real.sqrt (a^2+t^3/3)
def radial (t a : ℝ) : ℝ := t^2/(2*radius t a)
def swirl (t a : ℝ) : ℝ := 1/radius t a
def initialTemperature (a : ℝ) : ℝ := 2-1/(2*a^2)
def temperature (t a : ℝ) : ℝ :=
  2+4*t-t*Real.log (radius t a)-(t^4/4+1)/(2*(radius t a)^2)
def phase (t a : ℝ) : ℝ := 1/4+temperature t a-initialTemperature a
def rate (t a : ℝ) : ℝ := 4-Real.log (radius t a)-t^3/(radius t a)^2+
  (t^4/4+1)*t^2/(2*(radius t a)^4)
def pressureGradient (t a : ℝ) : ℝ :=
  -t*a/(radius t a)^2+(t^4/4+1)*a/(radius t a)^4
def energyD (t a : ℝ) : ℝ :=
  temperature t a-phase t a+((radial t a)^2+(swirl t a)^2)/2
def fluxD (t a : ℝ) : ℝ := radius t a*temperature t a*radial t a
def energyC (t a : ℝ) : ℝ := initialTemperature a-phase t a+(1/a)^2/2

theorem radius_domain (t a : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    0 < radius t a ∧ (radius t a)^2 = a^2+t^3/3 := by
  have h : 0 < a^2+t^3/3 := by positivity
  exact ⟨Real.sqrt_pos.2 h, Real.sq_sqrt (le_of_lt h)⟩

theorem radius_derivatives (t a : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (fun s => radius s a) (radial t a) t ∧
    HasDerivAt (radius t) (a/radius t a) a := by
  have hn : a^2+t^3/3 ≠ 0 := ne_of_gt (by positivity)
  constructor
  · convert (((((hasDerivAt_id t).pow 3).div_const 3).const_add (a^2)).sqrt hn)
      using 1 ; dsimp [radius, radial] ; ring
  · convert (((hasDerivAt_id a).pow 2).add_const (t^3/3)).sqrt hn using 1 ;
      dsimp [radius] ; ring

theorem velocity_derivatives (t a : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (fun s => radial s a)
      (t/radius t a-t^4/(4*(radius t a)^3)) t ∧
    HasDerivAt (fun s => swirl s a) (-t^2/(2*(radius t a)^3)) t := by
  have hr := (radius_derivatives t a ha ht).1
  have hn := ne_of_gt (radius_domain t a ha ht).1
  constructor
  · convert ((hasDerivAt_id t).pow 2).div (hr.const_mul 2)
      (mul_ne_zero (by norm_num) hn) using 1
    dsimp [radial]
    field_simp
    ring
  · convert hr.inv hn using 1
    · simp [swirl, one_div]
    · dsimp [radial]
      ring

theorem temperature_derivatives (t a : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (fun s => temperature s a) (rate t a) t ∧
    HasDerivAt (temperature t) (pressureGradient t a) a := by
  obtain ⟨hr, hra⟩ := radius_derivatives t a ha ht
  have hn := ne_of_gt (radius_domain t a ha ht).1
  have hn2 : 2*(radius t a)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hn)
  constructor
  · convert ((((hasDerivAt_id t).const_mul 4).const_add 2).sub
      ((hasDerivAt_id t).mul (hr.log hn))).sub
      (((((hasDerivAt_id t).pow 4).div_const 4).add_const 1).div
        ((hr.pow 2).const_mul 2) hn2) using 1
    dsimp [temperature, rate, radial]
    field_simp
    ring
  · convert (((hra.log hn).const_mul t).const_sub (2+4*t)).sub
      ((hasDerivAt_const a (t^4/4+1)).div ((hra.pow 2).const_mul 2) hn2) using 1
    dsimp [temperature, pressureGradient]
    field_simp
    ring

theorem coupled_D (t a : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    deriv (fun s => radius s a) t = radial t a ∧
    radius t a*deriv (radius t) a = a ∧
    deriv (fun s => radial s a) t-(swirl t a)^2/radius t a =
      -(radius t a/a)*deriv (temperature t) a ∧
    deriv (fun s => swirl s a) t+radial t a*swirl t a/radius t a = 0 ∧
    radius t a*swirl t a = 1 ∧
    deriv (fun s => phase s a) t = rate t a ∧
    deriv (fun s => energyD s a) t = -(1/a)*deriv (fluxD t) a := by
  obtain ⟨hr, hra⟩ := radius_derivatives t a ha ht
  obtain ⟨hu, hv⟩ := velocity_derivatives t a ha ht
  obtain ⟨hT, hp⟩ := temperature_derivatives t a ha ht
  have hn := ne_of_gt (radius_domain t a ha ht).1
  have hq : HasDerivAt (fun s => phase s a) (rate t a) t :=
    (hT.const_add (1/4)).sub_const (initialTemperature a)
  have he := (hT.sub hq).add (((hu.pow 2).add (hv.pow 2)).div_const 2)
  have hflux : HasDerivAt (fluxD t) (t^2/2*pressureGradient t a) a := by
    have heq : fluxD t =ᶠ[nhds a] (fun b => t^2/2*temperature t b) := by
      filter_upwards [((hra.continuousAt).eventually_ne hn)] with b hb
      dsimp [fluxD, radial]
      field_simp
      ; ring
    exact (hp.const_mul (t^2/2)).congr_of_eventuallyEq heq
  refine ⟨hr.deriv, ?_, ?_, ?_, ?_, hq.deriv, ?_⟩
  · rw [hra.deriv]; field_simp
  · rw [hu.deriv, hp.deriv]
    dsimp [swirl, pressureGradient]
    field_simp
    ; ring
  · rw [hv.deriv]; dsimp [radial, swirl]; field_simp; ring
  · dsimp [swirl]; field_simp
  · change deriv (fun s => temperature s a-phase s a+
      ((radial s a)^2+(swirl s a)^2)/2) t = _
    rw [he.deriv, hflux.deriv]
    dsimp [radial, swirl, pressureGradient]
    field_simp
    ; ring

theorem coupled_C (t a : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    deriv (fun _ : ℝ => a) t = 0 ∧
    deriv (fun _ : ℝ => 1/a) t = 0 ∧
    -(1/a)^2/a = -deriv initialTemperature a ∧
    deriv (fun s => energyC s a) t = -rate t a := by
  have han := ne_of_gt ha
  have hp := ((hasDerivAt_const a (1 : ℝ)).div
    (((hasDerivAt_id a).pow 2).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 han))).const_sub 2
  simp only [id_eq] at hp
  have hq := (((temperature_derivatives t a ha ht).1).const_add (1/4)).sub_const
    (initialTemperature a)
  refine ⟨by simp, by simp, ?_, ?_⟩
  · change -(1/a)^2/a = -deriv (fun x => 2-1/(2*x^2)) a
    rw [hp.deriv]; dsimp; field_simp; ring
  · exact ((hq.const_sub (initialTemperature a)).add_const ((1/a)^2/2)).deriv

theorem common_initial_data (a : ℝ) (ha : 0 < a) :
    radius 0 a = a ∧ radial 0 a = 0 ∧ swirl 0 a = 1/a ∧
    temperature 0 a = initialTemperature a ∧ phase 0 a = 1/4 := by
  have hr : radius 0 a = a := by simpa [radius] using Real.sqrt_sq (le_of_lt ha)
  simp [radial, swirl, temperature, phase, initialTemperature, hr]

theorem strict_material_speed_comparison (t a : ℝ) (ha : 0 < a) (ht : 0 < t) :
    a < radius t a ∧ 0 < swirl t a ∧ |swirl t a| < |1/a| := by
  obtain ⟨hr, hs⟩ := radius_domain t a ha (le_of_lt ht)
  have hcube : 0 < t^3 := pow_pos ht 3
  have har : a < radius t a := by nlinarith
  have hv : 0 < swirl t a := one_div_pos.2 hr
  refine ⟨har, hv, ?_⟩
  rw [abs_of_pos hv, abs_of_pos (one_div_pos.2 ha)]
  exact one_div_lt_one_div_of_lt ha har



theorem material_rotation_and_species (t a : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (fun s => radius s a*swirl s a) 0 t ∧
    HasDerivAt (fun s => (3/4 : ℝ)-phase s a) (-rate t a) t ∧
    (1/4 : ℝ)+(3/4-phase t a)+phase t a = 1 := by
  have hr := (radius_derivatives t a ha ht).1
  have hv := (velocity_derivatives t a ha ht).2
  have hn := ne_of_gt (radius_domain t a ha ht).1
  have hq := (((temperature_derivatives t a ha ht).1).const_add (1/4)).sub_const
    (initialTemperature a)
  refine ⟨?_, hq.const_sub (3/4), by ring⟩
  convert hr.mul hv using 1
  dsimp [radial, swirl]
  field_simp [hn]
  ring

theorem material_boundary_accounting (t a : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    fluxD t a = t^2/2*temperature t a ∧
    deriv (fun b => radius t b*radial t b) a = 0 ∧
    (radius t 2)^2-(radius t 1)^2 = 3 ∧
    deriv (fun s => radius s 1) t = radial t 1 ∧
    deriv (fun s => radius s 2) t = radial t 2 := by
  have hn := ne_of_gt (radius_domain t a ha ht).1
  have hra := (radius_derivatives t a ha ht).2
  have heq : (fun b => radius t b*radial t b) =ᶠ[nhds a]
      (fun _ => t^2/2) := by
    filter_upwards [hra.continuousAt.eventually_ne hn] with b hb
    dsimp [radial]
    field_simp
    ring
  have hd : HasDerivAt (fun b => radius t b*radial t b) 0 a :=
    (hasDerivAt_const a (t^2/2)).congr_of_eventuallyEq heq
  refine ⟨?_, hd.deriv, ?_, (radius_derivatives t 1 (by norm_num) ht).1.deriv,
    (radius_derivatives t 2 (by norm_num) ht).1.deriv⟩
  · dsimp [fluxD, radial]; field_simp; ring
  · rw [(radius_domain t 2 (by norm_num) ht).2,
      (radius_domain t 1 (by norm_num) ht).2]
    ring

theorem bounded_thermodynamic_domain (t a : ℝ)
    (ha0 : 1 ≤ a) (ha1 : a ≤ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1/32) :
    0 < rate t a ∧ 1/4 ≤ phase t a ∧ phase t a ≤ 1/2 ∧
    3/2 ≤ initialTemperature a ∧ 3/2 ≤ temperature t a := by
  have ha : 0 < a := by linarith
  obtain ⟨hr, hrs⟩ := radius_domain t a ha ht0
  have ha2 : 1 ≤ a^2 := by nlinarith only [ha0]
  have ht2 : t^2 ≤ t := by nlinarith only [ht0, ht1]
  have ht3 : 0 ≤ t^3 := pow_nonneg ht0 3
  have ht3t : t^3 ≤ t := by nlinarith only [mul_nonneg ht0 (by nlinarith only [ht2, ht1] : 0 ≤ 1-t^2)]
  have ht4t : t^4 ≤ t := by
    nlinarith only [ht2, mul_nonneg (sq_nonneg t) (by nlinarith only [ht2, ht1] : 0 ≤ 1-t^2)]
  have hr1 : 1 ≤ radius t a := by nlinarith only [ha2, hrs, hr, ht3]
  have hr3 : radius t a ≤ 3 := by nlinarith only [ha0, ha1, hrs, ht3t, ht1]
  have hrs1 : 1 ≤ (radius t a)^2 := by nlinarith only [hr1]
  have hl0 : 0 ≤ Real.log (radius t a) := Real.log_nonneg hr1
  have hl2 : Real.log (radius t a) ≤ 2 := by
    linarith only [hr3, Real.log_le_sub_one_of_pos hr]
  have hdiv3 : t^3/(radius t a)^2 ≤ 1 :=
    (div_le_iff (sq_pos_of_pos hr)).2 (by nlinarith only [ht3t, ht1, hrs1])
  have hlast : 0 ≤ (t^4/4+1)*t^2/(2*(radius t a)^4) := by positivity
  have hs : 0 < rate t a := by dsimp [rate]; linarith only [hl2, hdiv3, hlast]
  have hden : 1 ≤ a^2*(radius t a)^2 := one_le_mul_of_one_le_of_one_le ha2 hrs1
  have hdiff : 1/(2*a^2)-1/(2*(radius t a)^2) =
      t^3/(6*a^2*(radius t a)^2) := by
    have hcube : t^3 = 3*((radius t a)^2-a^2) := by linarith only [hrs]
    rw [hcube]
    field_simp
    ring
  have hd0 : 0 ≤ t^3/(6*a^2*(radius t a)^2) := by positivity
  have hd1 : t^3/(6*a^2*(radius t a)^2) ≤ t/6 := by
    apply (div_le_iff (by positivity : 0 < 6*a^2*(radius t a)^2)).2
    nlinarith only [ht3t, mul_nonneg ht0 (by linarith only [hden] : 0 ≤ a^2*(radius t a)^2-1)]
  have he0 : 0 ≤ t^4/(8*(radius t a)^2) := by positivity
  have he1 : t^4/(8*(radius t a)^2) ≤ t := by
    apply (div_le_iff (by positivity : 0 < 8*(radius t a)^2)).2
    nlinarith only [ht4t, ht0, mul_nonneg ht0 (by linarith only [hrs1] : 0 ≤ (radius t a)^2-1)]
  have htemp : temperature t a-initialTemperature a =
      4*t-t*Real.log (radius t a)-t^4/(8*(radius t a)^2)+
        t^3/(6*a^2*(radius t a)^2) := by
    rw [← hdiff]
    dsimp [temperature, initialTemperature]
    ring
  have hdelta0 : 0 ≤ temperature t a-initialTemperature a := by
    rw [htemp]
    nlinarith only [he1, hd0, ht0, mul_nonneg ht0 (by linarith only [hl2] : 0 ≤ 2-Real.log (radius t a))]
  have hdelta1 : temperature t a-initialTemperature a ≤ 1/4 := by
    rw [htemp]
    nlinarith only [he0, hd1, ht1, mul_nonneg ht0 hl0]
  have hi : 3/2 ≤ initialTemperature a := by
    have hb : 1/(2*a^2) ≤ 1/2 :=
      (div_le_iff (by positivity : 0 < 2*a^2)).2 (by nlinarith only [ha2])
    dsimp [initialTemperature]; linarith only [hb]
  refine ⟨hs, ?_, ?_, hi, ?_⟩
  · dsimp [phase]; linarith only [hdelta0]
  · dsimp [phase]; linarith only [hdelta1]
  · linarith only [hi, hdelta0]

end
end EnincaVortex.LatentRotating
````
