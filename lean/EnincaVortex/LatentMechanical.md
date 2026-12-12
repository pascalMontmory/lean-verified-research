# EnincaVortex/LatentMechanical — source et preuves en Markdown

[Source Lean](LatentMechanical.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `f2b7a4226f7d5f9de8c447a990e2771918ecb17eda2029d22bed097381332afa`.
- Déclarations de ce fichier dans le catalogue : **13**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaVortex.LatentMechanical.position_derivatives`
- `EnincaVortex.LatentMechanical.velocity_derivative`
- `EnincaVortex.LatentMechanical.thermodynamic_derivatives`
- `EnincaVortex.LatentMechanical.mechanical_energy_system`
- `EnincaVortex.LatentMechanical.common_initial_data`
- `EnincaVortex.LatentMechanical.boundary_flux`
- `EnincaVortex.LatentMechanical.admissible_bounds`
- `EnincaVortex.LatentMechanical.opposite_speed_responses`
- `EnincaVortex.LatentMechanical.uniform_conversion_no_speed_effect`
- `EnincaVortex.LatentMechanical.affine_integral`
- `EnincaVortex.LatentMechanical.total_phase_rate`
- `EnincaVortex.LatentMechanical.total_energy_formula`
- `EnincaVortex.LatentMechanical.integrated_energy_balance`

## Portée enregistrée

X\_t=u et X\_a=1 pour les champs construits.

Dérivée effective de u : -(1-chi)\*b\*t ; aucun signe supposé.

q\_t=s, T\_t=(1-chi)\*s et p\_a=(1-chi)\*b\*t dérivés des champs.

Même famille mobile : carte unitaire, gradient de vitesse nul, phase, quantité de mouvement et énergie avec puits explicite.

X=a, u=1, q=1/4, T=p=1 à t=0 pour tout chi,b.

Longueur 2 et flux net 2\*(1-chi)\*b\*t\*u ; traces dérivées, non imposées égales.

Bornes de s,q,T,u sur le rectangle pour chi=0 ou 1 et -1/8\<=b\<=1/8.

Modules C/D à t=1 : atténuation pour b=1/8, amplification pour b=-1/8. Ne prouve pas une comparaison tangentielle.

Pour b=0, s=1/4 et u=1 ; témoin mobile, pas cellule immobile.

Intégrale effective de A+B\*a sur \[-1,1\] égale à 2\*A ; auxiliaire de flux et énergie.

Intégrale de s sur \[-1,1\] égale à 1/2 pour tout b.

Intégrale de E égale à 3/2-chi\*t/2+u².

Dérivée de l’énergie intégrée égale au flux entrant moins le flux sortant et chi fois le taux total de conversion.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
EV-LAT001-P1; ev-source-lat001-mechanical-v1, LAT001-MECHANICAL.md S1-S5.
Synthetic 1D material model rho=R=cv=L=1, phase reference e=T-q.
Moving, force-free witnesses with explicit pressure work and ablation sink.
No water calibration, swirl, equal fixed-boundary or empirical conclusion.
-/
namespace EnincaVortex.LatentMechanical
noncomputable section

def rate (b a : ℝ) : ℝ := 1/4+b*a
def coupling (chi b : ℝ) : ℝ := (1-chi)*b
def position (chi b t a : ℝ) : ℝ := a+t-coupling chi b*t^3/6
def velocity (chi b t : ℝ) : ℝ := 1-coupling chi b*t^2/2
def phase (b t a : ℝ) : ℝ := 1/4+t*rate b a
def temperature (chi b t a : ℝ) : ℝ := 1+(1-chi)*t*rate b a
def pressure (chi b t a : ℝ) : ℝ := temperature chi b t a
def energy (chi b t a : ℝ) : ℝ :=
  temperature chi b t a-phase b t a+(velocity chi b t)^2/2
def flux (chi b t a : ℝ) : ℝ := pressure chi b t a*velocity chi b t

theorem position_derivatives (chi b t a : ℝ) :
    HasDerivAt (fun s => position chi b s a) (velocity chi b t) t ∧
    HasDerivAt (position chi b t) 1 a := by
  constructor
  · convert ((hasDerivAt_id t).const_add a).sub
      ((((hasDerivAt_id t).pow 3).const_mul (coupling chi b)).div_const 6) using 1
    dsimp [position, velocity]
    ring
  · exact ((hasDerivAt_id a).add_const t).sub_const (coupling chi b*t^3/6)

theorem velocity_derivative (chi b t : ℝ) :
    HasDerivAt (velocity chi b) (-coupling chi b*t) t := by
  convert (((((hasDerivAt_id t).pow 2).const_mul (coupling chi b)).div_const 2).const_sub 1)
    using 1
  dsimp [velocity]
  ring

theorem thermodynamic_derivatives (chi b t a : ℝ) :
    HasDerivAt (fun s => phase b s a) (rate b a) t ∧
    HasDerivAt (fun s => temperature chi b s a) ((1-chi)*rate b a) t ∧
    HasDerivAt (pressure chi b t) (coupling chi b*t) a := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using
      ((hasDerivAt_id t).mul_const (rate b a)).const_add (1/4)
  · simpa only [mul_one] using
      (((hasDerivAt_id t).const_mul (1-chi)).mul_const (rate b a)).const_add 1
  · convert ((((hasDerivAt_id a).const_mul b).const_add (1/4)).const_mul
      ((1-chi)*t)).const_add 1 using 1
    dsimp [pressure, temperature, rate, coupling]
    ring

theorem mechanical_energy_system (chi b t a : ℝ) :
    deriv (fun s => position chi b s a) t = velocity chi b t ∧
    deriv (position chi b t) a = 1 ∧
    deriv (fun _ : ℝ => velocity chi b t) a = 0 ∧
    deriv (fun s => phase b s a) t = rate b a ∧
    deriv (velocity chi b) t = -deriv (pressure chi b t) a ∧
    deriv (fun s => energy chi b s a) t =
      -deriv (flux chi b t) a-chi*rate b a := by
  obtain ⟨hX, hJ⟩ := position_derivatives chi b t a
  obtain ⟨hq, hT, hp⟩ := thermodynamic_derivatives chi b t a
  have hu := velocity_derivative chi b t
  have hE := (hT.sub hq).add ((hu.pow 2).div_const 2)
  have hF := hp.mul_const (velocity chi b t)
  refine ⟨hX.deriv, hJ.deriv, by simp, hq.deriv, ?_, ?_⟩
  · rw [hu.deriv, hp.deriv]; ring
  · change deriv (fun s => temperature chi b s a-phase b s a+
      (velocity chi b s)^2/2) t = _
    rw [hE.deriv]
    change _ = -deriv (fun x => pressure chi b t x*velocity chi b t) a-_
    rw [hF.deriv]
    ring

theorem common_initial_data (chi b a : ℝ) :
    position chi b 0 a = a ∧ velocity chi b 0 = 1 ∧
    phase b 0 a = 1/4 ∧ temperature chi b 0 a = 1 ∧ pressure chi b 0 a = 1 := by
  simp [position, velocity, phase, temperature, pressure]

theorem boundary_flux (chi b t : ℝ) :
    position chi b t 1-position chi b t (-1) = 2 ∧
    flux chi b t 1-flux chi b t (-1) =
      2*coupling chi b*t*velocity chi b t := by
  constructor <;> dsimp [position, flux, pressure, temperature, rate, coupling] <;> ring

theorem admissible_bounds (chi b t a : ℝ) (hc : chi = 0 ∨ chi = 1)
    (hb0 : -(1/8) ≤ b) (hb1 : b ≤ 1/8)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha0 : -1 ≤ a) (ha1 : a ≤ 1) :
    1/8 ≤ rate b a ∧ rate b a ≤ 3/8 ∧
    1/4 ≤ phase b t a ∧ phase b t a ≤ 5/8 ∧
    1 ≤ temperature chi b t a ∧ temperature chi b t a ≤ 11/8 ∧
    15/16 ≤ velocity chi b t ∧ velocity chi b t ≤ 17/16 := by
  have hba0 : -(1/8) ≤ b*a := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ b+1/8) (by linarith : 0 ≤ a+1),
      mul_nonneg (by linarith : 0 ≤ 1/8-b) (by linarith : 0 ≤ 1-a)]
  have hba1 : b*a ≤ 1/8 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ b+1/8) (by linarith : 0 ≤ 1-a),
      mul_nonneg (by linarith : 0 ≤ 1/8-b) (by linarith : 0 ≤ a+1)]
  have hs0 : 1/8 ≤ rate b a := by dsimp [rate]; linarith
  have hs1 : rate b a ≤ 3/8 := by dsimp [rate]; linarith
  have hts0 : 0 ≤ t*rate b a := mul_nonneg ht0 (by linarith)
  have hts1 : t*rate b a ≤ 3/8 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-t) (by linarith : 0 ≤ rate b a)]
  have ht2 : t^2 ≤ 1 := by nlinarith
  have hbt0 : -(1/8) ≤ b*t^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ b+1/8) (sq_nonneg t)]
  have hbt1 : b*t^2 ≤ 1/8 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1/8-b) (sq_nonneg t)]
  refine ⟨hs0, hs1, ?_, ?_, ?_⟩
  · dsimp [phase]; linarith
  · dsimp [phase]; linarith
  · rcases hc with rfl | rfl <;> dsimp [temperature, velocity, coupling] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith only [hts0, hts1, hbt0, hbt1]

theorem opposite_speed_responses :
    |velocity 0 (1/8) 1| = 15/16 ∧ |velocity 1 (1/8) 1| = 1 ∧
    |velocity 0 (1/8) 1| < |velocity 1 (1/8) 1| ∧
    |velocity 0 (-1/8) 1| = 17/16 ∧ |velocity 1 (-1/8) 1| = 1 ∧
    |velocity 1 (-1/8) 1| < |velocity 0 (-1/8) 1| := by
  norm_num [velocity, coupling, abs_div]

theorem uniform_conversion_no_speed_effect (chi t a : ℝ) :
    rate 0 a = 1/4 ∧ velocity chi 0 t = 1 := by
  simp [rate, velocity, coupling]


-- This integral is used for both phase removal and total mechanical energy.
theorem affine_integral (A B : ℝ) :
    (∫ a in (-1 : ℝ)..1, A+B*a) = 2*A := by
  have hd : ∀ a : ℝ, HasDerivAt (fun x => A*x+B*x^2/2) (A+B*a) a := by
    intro a
    convert ((hasDerivAt_id a).const_mul A).add
      ((((hasDerivAt_id a).pow 2).const_mul B).div_const 2) using 1
    dsimp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a _ => hd a) ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable
      (-1 : ℝ) 1)
  calc
    (∫ a in (-1 : ℝ)..1, A+B*a) =
        (A*1+B*1^2/2)-(A*(-1)+B*(-1)^2/2) := hi
    _ = 2*A := by ring

theorem total_phase_rate (b : ℝ) :
    (∫ a in (-1 : ℝ)..1, rate b a) = 1/2 := by
  unfold rate
  rw [affine_integral]
  norm_num

def totalEnergy (chi b t : ℝ) : ℝ := ∫ a in (-1 : ℝ)..1, energy chi b t a

theorem total_energy_formula (chi b t : ℝ) :
    totalEnergy chi b t = 3/2-chi*t/2+(velocity chi b t)^2 := by
  have heq : energy chi b t = fun a =>
      (3/4-chi*t/4+(velocity chi b t)^2/2)+(-chi*t*b)*a := by
    funext a
    dsimp [energy, temperature, phase, rate]
    ring
  unfold totalEnergy
  rw [heq, affine_integral]
  ring

theorem integrated_energy_balance (chi b t : ℝ) :
    deriv (totalEnergy chi b) t = flux chi b t (-1)-flux chi b t 1-
      chi*(∫ a in (-1 : ℝ)..1, rate b a) := by
  have heq : totalEnergy chi b = fun s => 3/2-chi*s/2+(velocity chi b s)^2 := by
    funext s
    exact total_energy_formula chi b s
  have hd := (((((hasDerivAt_id t).const_mul chi).div_const 2).const_sub (3/2))).add
    ((velocity_derivative chi b t).pow 2)
  simp only [id_eq] at hd
  rw [heq, hd.deriv, total_phase_rate]
  dsimp [flux, pressure, temperature, rate, coupling]
  ring

end
end EnincaVortex.LatentMechanical
````
