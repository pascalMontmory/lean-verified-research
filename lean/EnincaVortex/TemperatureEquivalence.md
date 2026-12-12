# EnincaVortex/TemperatureEquivalence — source et preuves en Markdown

[Source Lean](TemperatureEquivalence.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `ac6166f7a3c6aabb009fd9453c36a36a09228d6f25d10c70a962035b6619059a`.
- Déclarations de ce fichier dans le catalogue : **8**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaVortex.TemperatureEquivalence.mixture_differentiable`
- `EnincaVortex.TemperatureEquivalence.internal_differentiable`
- `EnincaVortex.TemperatureEquivalence.enthalpy_internal`
- `EnincaVortex.TemperatureEquivalence.total_iff_temperature`
- `EnincaVortex.TemperatureEquivalence.temperature_iff_specific_source`
- `EnincaVortex.TemperatureEquivalence.temperature_iff_rate`
- `EnincaVortex.TemperatureEquivalence.temperature_zero_capacity_iff`
- `EnincaVortex.TemperatureEquivalence.temperature_no_latent_iff`

## Portée enregistrée

Differentiability of mixture enthalpy from differentiable fractions and temperature at z and phase enthalpies at T(z); no balance premise.

Differentiability of e=h\_mix-p/rho derived from those field and phase hypotheses plus differentiable rho,p and rho(z) nonzero. No internal energy balance assumed.

Equality of fields (h\_mix-p/rho)+p/rho=h\_mix. Auxiliary allowing derivative rewriting, algebraic even at rho=0 under Lean totalized division; no physical vacuum statement.

D1 with normalized fractions and D2, differentiable rho,p,fractions,T,phase enthalpies,v,tau, symmetric stress and rho(z)\>0 imply D3 iff rho cp\_m D\_v T=D\_v p+tau:grad(v)-div(j\_Q)+Q+L\*m, with e defined as h\_mix-p/rho. Reuses EnergyEnthalpy.total\_iff\_enthalpy and EnthalpyTransport.species\_enthalpy\_balance; no energy balance premise or physical speed conclusion.

For rho(z) nonzero, the temperature equation with volumetric source L\*m is equivalent to D5 with rho\*L\*(m/rho). No kinetics, physical vacuum extension or new balance is assumed.

The temperature equation determines the displayed material rate by division when rho(z) and cp\_m(z) are nonzero; no sign or physical realization is inferred. Algebraic reformulation only.

At cp\_m(z)=0 the temperature equation is equivalent to thermalPower+L\*m=0. Compatibility only; this equality supplies no isolated material temperature rate.

For m=0 or L(T(z))=0, the temperature equation reduces to rho cp\_m D\_v T=thermalPower. This removes one source term, not every moisture effect or velocity coupling.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaVortex.EnergyEnthalpy

/-!
EV-E010/D5, source ev-source-ev004-energy-closure-v1, S2 D1-D3 and S3 D4-D5.
Base 9cbebb747422e2f2bacb212d5810a0a59f85dbbf. The internal energy is defined
from temperature-only phase enthalpies, not postulated to satisfy a balance.
All differential operators and the two prerequisite energy/transport proofs
are reused unchanged. This is a local conditional equivalence, not causality.
-/
namespace EnincaVortex.TemperatureEquivalence

open SpeciesBalance EnthalpyTransport EnergyEnthalpy

noncomputable section

def mixtureInternalEnergy (rho qa qv qc T p : Field) (ha hv hl : ℝ → ℝ) : Field :=
  fun z => mixtureEnthalpy qa qv qc T ha hv hl z - p z / rho z

def thermalPower (v jQ : Velocity) (p Q : Field) (t : Stress) (z : Event) : ℝ :=
  material v p z + contraction t v z - divergence jQ z + Q z

-- m is a volumetric phase transfer rate; no additional latent source in D3.
def temperatureBalance (v jQ : Velocity) (rho qa qv qc T p Q : Field)
    (ha hv hl : ℝ → ℝ) (t : Stress) (z : Event) (m : ℝ) : Prop :=
  rho z * mixtureHeatCapacity qa qv qc T ha hv hl z * material v T z =
    thermalPower v jQ p Q t z + latentHeat hv hl (T z) * m

theorem mixture_differentiable
    (qa qv qc T : Field) (ha hv hl : ℝ → ℝ) (z : Event)
    (hqa : DifferentiableAt ℝ qa z) (hqv : DifferentiableAt ℝ qv z)
    (hqc : DifferentiableAt ℝ qc z) (hT : DifferentiableAt ℝ T z)
    (hha : DifferentiableAt ℝ ha (T z)) (hhv : DifferentiableAt ℝ hv (T z))
    (hhl : DifferentiableAt ℝ hl (T z)) :
    DifferentiableAt ℝ (mixtureEnthalpy qa qv qc T ha hv hl) z := by
  exact ((hqa.mul (hha.comp z hT)).add (hqv.mul (hhv.comp z hT))).add
    (hqc.mul (hhl.comp z hT))

theorem internal_differentiable
    (rho qa qv qc T p : Field) (ha hv hl : ℝ → ℝ) (z : Event)
    (hr : DifferentiableAt ℝ rho z) (hp : DifferentiableAt ℝ p z)
    (hqa : DifferentiableAt ℝ qa z) (hqv : DifferentiableAt ℝ qv z)
    (hqc : DifferentiableAt ℝ qc z) (hT : DifferentiableAt ℝ T z)
    (hha : DifferentiableAt ℝ ha (T z)) (hhv : DifferentiableAt ℝ hv (T z))
    (hhl : DifferentiableAt ℝ hl (T z)) (hne : rho z ≠ 0) :
    DifferentiableAt ℝ (mixtureInternalEnergy rho qa qv qc T p ha hv hl) z := by
  exact (mixture_differentiable qa qv qc T ha hv hl z hqa hqv hqc hT hha hhv hhl).sub
    (hp.mul (hr.inv hne))

-- Equality of fields, so it may be rewritten underneath the actual derivative.
-- Algebraic at vacuum too; no differentiability or physical vacuum claim follows.
theorem enthalpy_internal
    (rho qa qv qc T p : Field) (ha hv hl : ℝ → ℝ) :
    enthalpy (mixtureInternalEnergy rho qa qv qc T p ha hv hl) p rho =
      mixtureEnthalpy qa qv qc T ha hv hl := by
  funext z
  exact sub_add_cancel _ _

-- D1 and D2 are premises; neither D3 nor D5 is a premise of this equivalence.
theorem total_iff_temperature
    (v f jQ : Velocity) (rho qa qv qc T p Q : Field) (ha hv hl : ℝ → ℝ)
    (t : Stress) (z : Event) (m : ℝ)
    (hr : DifferentiableAt ℝ rho z) (hp : DifferentiableAt ℝ p z)
    (hqa : DifferentiableAt ℝ qa z) (hqv : DifferentiableAt ℝ qv z)
    (hqc : DifferentiableAt ℝ qc z) (hT : DifferentiableAt ℝ T z)
    (hha : DifferentiableAt ℝ ha (T z)) (hhv : DifferentiableAt ℝ hv (T z))
    (hhl : DifferentiableAt ℝ hl (T z))
    (hvel : ∀ i, DifferentiableAt ℝ (v i) z)
    (ht : ∀ i j, DifferentiableAt ℝ (t i j) z)
    (symm : ∀ i j, t i j = t j i) (hpos : 0 < rho z)
    (partition : ∀ y, qa y + qv y + qc y = 1)
    (air : conservative v (fun y => rho y * qa y) z = 0)
    (vapour : conservative v (fun y => rho y * qv y) z = -m)
    (liquid : conservative v (fun y => rho y * qc y) z = m)
    (momentum : ∀ i, rho z * material v (v i) z =
      -gradient p i z + stressDiv t i z + rho z * f i z) :
    totalBalance v f jQ rho (mixtureInternalEnergy rho qa qv qc T p ha hv hl) p Q t z ↔
      temperatureBalance v jQ rho qa qv qc T p Q ha hv hl t z m := by
  have he := internal_differentiable rho qa qv qc T p ha hv hl z hr hp
    hqa hqv hqc hT hha hhv hhl (ne_of_gt hpos)
  rw [total_iff_enthalpy v f jQ rho qa qv qc _ p Q t z m hr hqa hqv hqc he hp
    hvel ht symm hpos partition air vapour liquid momentum,
    enthalpy_internal,
    species_enthalpy_balance v rho qa qv qc T ha hv hl z m
      hr hqa hqv hqc hT hvel hha hhv hhl partition air vapour liquid]
  unfold temperatureBalance thermalPower
  constructor <;> intro h <;> linarith

-- Exact D5 convention sigma=m/rho, with the density exclusion made explicit.
theorem temperature_iff_specific_source
    (v jQ : Velocity) (rho qa qv qc T p Q : Field) (ha hv hl : ℝ → ℝ)
    (t : Stress) (z : Event) (m : ℝ) (hne : rho z ≠ 0) :
    temperatureBalance v jQ rho qa qv qc T p Q ha hv hl t z m ↔
      rho z * mixtureHeatCapacity qa qv qc T ha hv hl z * material v T z =
        thermalPower v jQ p Q t z + rho z * latentHeat hv hl (T z) * (m / rho z) := by
  have h : rho z * latentHeat hv hl (T z) * (m / rho z) =
      latentHeat hv hl (T z) * m := by
    field_simp
    ring
  rw [h]
  rfl

-- The undivided equivalence above has no heat-capacity sign restriction.
theorem temperature_iff_rate
    (v jQ : Velocity) (rho qa qv qc T p Q : Field) (ha hv hl : ℝ → ℝ)
    (t : Stress) (z : Event) (m : ℝ) (hr : rho z ≠ 0)
    (hcp : mixtureHeatCapacity qa qv qc T ha hv hl z ≠ 0) :
    temperatureBalance v jQ rho qa qv qc T p Q ha hv hl t z m ↔
      material v T z =
        (thermalPower v jQ p Q t z + latentHeat hv hl (T z) * m) /
          (rho z * mixtureHeatCapacity qa qv qc T ha hv hl z) := by
  unfold temperatureBalance
  rw [eq_div_iff (mul_ne_zero hr hcp)]
  rw [mul_comm (material v T z)]

-- At cp=0 the equation imposes compatibility of sources, not a temperature rate.
theorem temperature_zero_capacity_iff
    (v jQ : Velocity) (rho qa qv qc T p Q : Field) (ha hv hl : ℝ → ℝ)
    (t : Stress) (z : Event) (m : ℝ)
    (hcp : mixtureHeatCapacity qa qv qc T ha hv hl z = 0) :
    temperatureBalance v jQ rho qa qv qc T p Q ha hv hl t z m ↔
      thermalPower v jQ p Q t z + latentHeat hv hl (T z) * m = 0 := by
  simp [temperatureBalance, hcp, eq_comm]

-- Absence of net conversion or zero latent heat removes just this source term.
theorem temperature_no_latent_iff
    (v jQ : Velocity) (rho qa qv qc T p Q : Field) (ha hv hl : ℝ → ℝ)
    (t : Stress) (z : Event) (m : ℝ) (hzero : m = 0 ∨ latentHeat hv hl (T z) = 0) :
    temperatureBalance v jQ rho qa qv qc T p Q ha hv hl t z m ↔
      rho z * mixtureHeatCapacity qa qv qc T ha hv hl z * material v T z =
        thermalPower v jQ p Q t z := by
  rcases hzero with hm | hL
  · simp [temperatureBalance, hm]
  · simp [temperatureBalance, hL]

end
end EnincaVortex.TemperatureEquivalence
````
