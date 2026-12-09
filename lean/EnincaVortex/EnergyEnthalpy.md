# EnincaVortex/EnergyEnthalpy — source et preuves en Markdown

[Source Lean](EnergyEnthalpy.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `1670f92f2f1f2640c993d5b9828a87e4785510cf73a3c7000b6cbcf31f572df0`.
- Déclarations de ce fichier dans le catalogue : **8**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `EnincaVortex.EnergyEnthalpy.kinetic_differentiable`
- `EnincaVortex.EnergyEnthalpy.kinetic_material`
- `EnincaVortex.EnergyEnthalpy.stress_power`
- `EnincaVortex.EnergyEnthalpy.kinetic_of_momentum`
- `EnincaVortex.EnergyEnthalpy.material_quotient`
- `EnincaVortex.EnergyEnthalpy.enthalpy_material`
- `EnincaVortex.EnergyEnthalpy.total_flux_split`
- `EnincaVortex.EnergyEnthalpy.total_iff_enthalpy`

## Portée enregistrée

Differentiability at z of half the Euclidean sum of velocity squares, from differentiability of all three components.

Actual material derivative of the kinetic energy equals v dot D\_v v; differentiable velocity at z, no balance premise and no density restriction.

div(tau v)=v dot div(tau)+tau:grad(v) for differentiable velocity and stress components at z and fieldwise symmetric tau. Explicit Cartesian indices.

Derives rho D\_v K=-v dot grad(p)+div(tau) dot v+rho f dot v from componentwise D2 and velocity differentiability. No kinetic balance assumed, no density division.

Actual material derivative of p/rho for differentiable p,rho at z with rho(z) nonzero. No inference at vacuum or physical divergence.

Under total mass balance, differentiable rho,e,p,v and rho(z) nonzero, rho D\_v(e+p/rho)=rho D\_v e+D\_v p+p div(v). Mass is a premise only for this auxiliary.

Differential expansion of the complete conservative D3 flux (rho E+p)v for differentiable rho,E,p,v. No energy balance premise.

From D1 with normalized species, D2, differentiable rho,fractions,e,p,v,tau, symmetric stress and rho(z)\>0: D3 iff rho D\_v(e+p/rho)=D\_v p+tau:grad(v)-div(j\_Q)+Q. Total mass and kinetic balance derived; no internal or enthalpy balance premise. One residual EV-E010 obligation, not D5, PDE existence, phase closure or physical causality.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaVortex.EnthalpyTransport
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
EV-E010 residual linked to EV-E009. Source: ev-source-ev004-energy-closure-v1,
ENERGY-CLOSURE-EV004.md S2 D1-D3 and S3, paragraph before D5.
Local classical Cartesian fields; stress index = force component, flux direction.
No kinetic/internal/enthalpy balance is a premise of the main equivalence.
-/
namespace EnincaVortex.EnergyEnthalpy
open SpeciesBalance EnthalpyTransport
noncomputable section
abbrev Stress := Fin 3 → Velocity

def dot (a b : Velocity) (z : Event) : ℝ :=
  a 0 z * b 0 z + a 1 z * b 1 z + a 2 z * b 2 z

def divergence (a : Velocity) (z : Event) : ℝ :=
  coordDeriv (a 0) z 1 + coordDeriv (a 1) z 2 + coordDeriv (a 2) z 3

def gradient (p : Field) : Velocity := fun i z => coordDeriv p z i.succ

def stressDiv (t : Stress) : Velocity := fun i z => divergence (t i) z

def stressFlux (t : Stress) (v : Velocity) : Velocity := fun i z => dot (t i) v z

def contraction (t : Stress) (v : Velocity) (z : Event) : ℝ :=
  dot (t 0) (gradient (v 0)) z + dot (t 1) (gradient (v 1)) z +
    dot (t 2) (gradient (v 2)) z

def kinetic (v : Velocity) : Field := fun z => (1 / 2 : ℝ) * dot v v z

def totalEnergy (e : Field) (v : Velocity) : Field := fun z => e z + kinetic v z

def enthalpy (e p rho : Field) : Field := fun z => e z + p z / rho z

-- All fields used inside derivatives are genuinely differentiable at z.
theorem kinetic_differentiable (v : Velocity) (z : Event)
    (hv : ∀ i, DifferentiableAt ℝ (v i) z) :
    DifferentiableAt ℝ (kinetic v) z := by
  exact (((hv 0).mul (hv 0)).add ((hv 1).mul (hv 1)) |>.add
    ((hv 2).mul (hv 2))).const_mul (1 / 2)

theorem kinetic_material (v : Velocity) (z : Event)
    (hv : ∀ i, DifferentiableAt ℝ (v i) z) :
    material v (kinetic v) z = dot v (fun i y => material v (v i) y) z := by
  have hd : DifferentiableAt ℝ (dot v v) z :=
    (((hv 0).mul (hv 0)).add ((hv 1).mul (hv 1))).add ((hv 2).mul (hv 2))
  unfold kinetic
  rw [material_mul v (fun _ => (1 / 2 : ℝ)) (dot v v) z (differentiableAt_const _) hd]
  unfold dot
  rw [material_add v _ _ z (((hv 0).mul (hv 0)).add ((hv 1).mul (hv 1)))
      ((hv 2).mul (hv 2)),
    material_add v _ _ z ((hv 0).mul (hv 0)) ((hv 1).mul (hv 1)),
    material_mul v _ _ z (hv 0) (hv 0),
    material_mul v _ _ z (hv 1) (hv 1),
    material_mul v _ _ z (hv 2) (hv 2)]
  simp [material, coordDeriv, fderiv_const]
  ring

theorem stress_power (t : Stress) (v : Velocity) (z : Event)
    (ht : ∀ i j, DifferentiableAt ℝ (t i j) z)
    (hv : ∀ i, DifferentiableAt ℝ (v i) z)
    (symm : ∀ i j, t i j = t j i) :
    divergence (stressFlux t v) z = dot (stressDiv t) v z + contraction t v z := by
  have hd (i : Fin 3) (k : Fin 4) :
      coordDeriv (fun y => dot (t i) v y) z k =
        t i 0 z * coordDeriv (v 0) z k + v 0 z * coordDeriv (t i 0) z k +
        (t i 1 z * coordDeriv (v 1) z k + v 1 z * coordDeriv (t i 1) z k) +
        (t i 2 z * coordDeriv (v 2) z k + v 2 z * coordDeriv (t i 2) z k) := by
    unfold dot
    rw [partial_add _ _ z k (((ht i 0).mul (hv 0)).add ((ht i 1).mul (hv 1)))
      ((ht i 2).mul (hv 2)),
      partial_add _ _ z k ((ht i 0).mul (hv 0)) ((ht i 1).mul (hv 1)),
      partial_mul _ _ z k (ht i 0) (hv 0),
      partial_mul _ _ z k (ht i 1) (hv 1),
      partial_mul _ _ z k (ht i 2) (hv 2)]
  unfold divergence stressFlux
  rw [hd 0 1, hd 1 2, hd 2 3]
  simp only [stressDiv, divergence, contraction, gradient, dot]
  rw [symm 0 1, symm 0 2, symm 1 2]
  simp only [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
    show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  ring

-- Kinetic balance derived by dotting the componentwise D2 with v.
theorem kinetic_of_momentum (v f : Velocity) (rho p : Field) (t : Stress) (z : Event)
    (hv : ∀ i, DifferentiableAt ℝ (v i) z)
    (momentum : ∀ i, rho z * material v (v i) z =
      -gradient p i z + stressDiv t i z + rho z * f i z) :
    rho z * material v (kinetic v) z =
      -dot v (gradient p) z + dot (stressDiv t) v z + rho z * dot f v z := by
  rw [kinetic_material v z hv]
  have h0 := momentum 0
  have h1 := momentum 1
  have h2 := momentum 2
  simp only [dot]
  nlinarith [congrArg (fun x => v 0 z * x) h0,
    congrArg (fun x => v 1 z * x) h1, congrArg (fun x => v 2 z * x) h2]

-- Quotient chain rule; rho=0 is explicitly excluded, not called a singularity.
theorem material_quotient (v : Velocity) (p rho : Field) (z : Event)
    (hp : DifferentiableAt ℝ p z) (hr : DifferentiableAt ℝ rho z)
    (hne : rho z ≠ 0) :
    material v (fun y => p y / rho y) z =
      material v p z / rho z - p z * material v rho z / (rho z)^2 := by
  have hi : DifferentiableAt ℝ (fun x : ℝ => x⁻¹) (rho z) := differentiableAt_inv.mpr hne
  have hir : DifferentiableAt ℝ (fun y => (rho y)⁻¹) z := hi.comp z hr
  simp only [div_eq_mul_inv]
  rw [material_mul v p (fun y => (rho y)⁻¹) z hp hir,
    material_comp v rho (fun x : ℝ => x⁻¹) z hr hi]
  rw [deriv_inv]
  ring

-- Exact identity relating the internal and enthalpy residuals under mass balance.
theorem enthalpy_material (v : Velocity) (rho e p : Field) (z : Event)
    (hr : DifferentiableAt ℝ rho z) (he : DifferentiableAt ℝ e z)
    (hp : DifferentiableAt ℝ p z) (hv : ∀ i, DifferentiableAt ℝ (v i) z)
    (hne : rho z ≠ 0) (mass : conservative v rho z = 0) :
    rho z * material v (enthalpy e p rho) z =
      rho z * material v e z + material v p z + p z * divergence v z := by
  have hm := conservative_eq_material v rho z hr hv
  rw [mass] at hm
  change 0 = material v rho z + rho z * divergence v z at hm
  unfold enthalpy
  rw [material_add v e (fun y => p y / rho y) z he (hp.mul (hr.inv hne)),
    material_quotient v p rho z hp hr hne]
  have hm' : material v rho z = -rho z * divergence v z := by linarith
  rw [hm']
  field_simp
  ring

-- D3 is written with the full flux (rho E+p)v, not a presumed internal balance.
def totalBalance (v f jQ : Velocity) (rho e p Q : Field) (t : Stress) (z : Event) : Prop :=
  coordDeriv (fun y => rho y * totalEnergy e v y) z 0 +
    divergence (fun i y => (rho y * totalEnergy e v y + p y) * v i y) z =
      divergence (stressFlux t v) z - divergence jQ z + rho z * dot f v z + Q z

theorem total_flux_split (v : Velocity) (rho E p : Field) (z : Event)
    (hr : DifferentiableAt ℝ rho z) (hE : DifferentiableAt ℝ E z)
    (hp : DifferentiableAt ℝ p z) (hv : ∀ i, DifferentiableAt ℝ (v i) z) :
    coordDeriv (fun y => rho y * E y) z 0 +
      divergence (fun i y => (rho y * E y + p y) * v i y) z =
    conservative v (fun y => rho y * E y) z +
      dot v (gradient p) z + p z * divergence v z := by
  have hx (i : Fin 3) (k : Fin 4) :
      coordDeriv (fun y => (rho y * E y + p y) * v i y) z k =
      (rho z * E z + p z) * coordDeriv (v i) z k +
        v i z * (coordDeriv (fun y => rho y * E y) z k + coordDeriv p z k) := by
    rw [partial_mul _ _ z k ((hr.mul hE).add hp) (hv i),
      partial_add _ _ z k (hr.mul hE) hp]
  have hy (i : Fin 3) (k : Fin 4) :
      coordDeriv (fun y => rho y * E y * v i y) z k =
      rho z * E z * coordDeriv (v i) z k +
        v i z * coordDeriv (fun y => rho y * E y) z k :=
    partial_mul _ _ z k (hr.mul hE) (hv i)
  simp only [divergence, conservative, dot, gradient, hx, hy]
  simp only [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
    show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  ring

-- Main obligation: D1 and D2 imply the equivalence; D3 is either side of iff.
theorem total_iff_enthalpy
    (v f jQ : Velocity) (rho qa qv qc e p Q : Field) (t : Stress) (z : Event) (m : ℝ)
    (hr : DifferentiableAt ℝ rho z) (ha : DifferentiableAt ℝ qa z)
    (hqv : DifferentiableAt ℝ qv z) (hc : DifferentiableAt ℝ qc z)
    (he : DifferentiableAt ℝ e z) (hp : DifferentiableAt ℝ p z)
    (hv : ∀ i, DifferentiableAt ℝ (v i) z)
    (ht : ∀ i j, DifferentiableAt ℝ (t i j) z)
    (symm : ∀ i j, t i j = t j i) (hpos : 0 < rho z)
    (partition : ∀ y, qa y + qv y + qc y = 1)
    (air : conservative v (fun y => rho y * qa y) z = 0)
    (vapour : conservative v (fun y => rho y * qv y) z = -m)
    (liquid : conservative v (fun y => rho y * qc y) z = m)
    (momentum : ∀ i, rho z * material v (v i) z =
      -gradient p i z + stressDiv t i z + rho z * f i z) :
    totalBalance v f jQ rho e p Q t z ↔
      rho z * material v (enthalpy e p rho) z =
        material v p z + contraction t v z - divergence jQ z + Q z := by
  have mass := total_mass_of_species v rho qa qv qc z m hr ha hqv hc hv
    partition air vapour liquid
  have hk := kinetic_of_momentum v f rho p t z hv momentum
  have hh := enthalpy_material v rho e p z hr he hp hv (ne_of_gt hpos) mass
  have hd := kinetic_differentiable v z hv
  unfold totalBalance
  rw [total_flux_split v rho (totalEnergy e v) p z hr (he.add hd) hp hv,
    conservative_product v rho (totalEnergy e v) z hr (he.add hd) hv,
    mass, mul_zero, zero_add, stress_power t v z ht hv symm]
  unfold totalEnergy
  rw [material_add v e (kinetic v) z he hd]
  constructor <;> intro h <;> nlinarith
end
end EnincaVortex.EnergyEnthalpy
````
