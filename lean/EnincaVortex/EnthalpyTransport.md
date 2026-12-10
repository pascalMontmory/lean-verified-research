# EnincaVortex/EnthalpyTransport — source et preuves en Markdown

[Source Lean](EnthalpyTransport.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `7d91e9f609811389c0b90f5e115187cfeb03e95a112fbe4a12197dc0cd4cc66e`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `EnincaVortex.EnthalpyTransport.material_mul`
- `EnincaVortex.EnthalpyTransport.material_comp`
- `EnincaVortex.EnthalpyTransport.mixture_material_chain`
- `EnincaVortex.EnthalpyTransport.species_enthalpy_balance`
- `EnincaVortex.EnthalpyTransport.species_enthalpy_divided`

## Portée enregistrée

Actual material derivative product rule for two fields differentiable at z; reuses SpeciesBalance.partial\_mul. No balance or physical causality.

Actual material chain rule D\_v(h composed with T)=deriv h(T(z))\*D\_v T, with DifferentiableAt T at z and h at T(z); no independent rate symbol or chain-rule premise.

Differentiable fractions, T and three temperature-only phase enthalpies: D\_v h=cp\_m D\_v T+ha D\_v qa+hv D\_v qv+hl D\_v qc. No D1 or energy equation assumed.

D1 with sources (0,-m,m), normalized fractions and differentiable rho, fractions, T, velocity and phase enthalpies implies rho D\_v h=rho cp\_m D\_v T-L\*m. Total mass is derived by EV-E008. No sign hypothesis on rho,m,L,cp\_m; vacuum included algebraically. No derivation from D3, phase kinetics or velocity effect.

Same D1 and differentiability hypotheses plus rho(z)\>0 imply D\_v h=cp\_m D\_v T-L\*(m/rho). No division by cp\_m, no D3-to-D5 implication or physical speed conclusion.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaVortex.SpeciesBalance
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp

/-!
EV-E010, bounded enthalpy-transport prerequisite, base bcc777a10b94.
Source: ev-source-ev004-energy-closure-v1, ENERGY-CLOSURE-EV004.md S3,
D4 and the step toward D5; D1 is reused from SpeciesBalance.
Primary antecedent: Kelleners 2003, PDF p.9 / printed p.57, unnumbered
mixture enthalpy and (5.1). Phase enthalpies depend only on temperature.
Actual Frechet derivatives in Cartesian space-time, not independent rate symbols.
No total-energy-to-enthalpy derivation, caloric calibration or velocity conclusion.
-/
namespace EnincaVortex.EnthalpyTransport

open SpeciesBalance

noncomputable section

def mixtureEnthalpy (qa qv qc T : Field) (ha hv hl : ℝ → ℝ) : Field :=
  fun z => qa z * ha (T z) + qv z * hv (T z) + qc z * hl (T z)

def latentHeat (hv hl : ℝ → ℝ) (temperature : ℝ) : ℝ :=
  hv temperature - hl temperature

def mixtureHeatCapacity (qa qv qc T : Field) (ha hv hl : ℝ → ℝ) : Field :=
  fun z => qa z * deriv ha (T z) + qv z * deriv hv (T z) +
    qc z * deriv hl (T z)

-- Product rule for the existing material operator; no new derivative operator.
theorem material_mul (v : Velocity) (f g : Field) (z : Event)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    material v (fun y => f y * g y) z =
      f z * material v g z + g z * material v f z := by
  simp only [material, partial_mul f g z _ hf hg]
  ring

-- The scalar derivative is deriv h, justified by differentiability at T(z).
theorem material_comp (v : Velocity) (T : Field) (h : ℝ → ℝ) (z : Event)
    (hT : DifferentiableAt ℝ T z) (hh : DifferentiableAt ℝ h (T z)) :
    material v (fun y => h (T y)) z = deriv h (T z) * material v T z := by
  have hd := hh.hasDerivAt.comp_hasFDerivAt z hT.hasFDerivAt
  change HasFDerivAt (fun y => h (T y)) _ z at hd
  simp [material, coordDeriv, hd.fderiv]
  ring

-- Pure chain rule, before any species or energy equation is imposed.
theorem mixture_material_chain
    (v : Velocity) (qa qv qc T : Field) (ha hv hl : ℝ → ℝ) (z : Event)
    (hqa : DifferentiableAt ℝ qa z) (hqv : DifferentiableAt ℝ qv z)
    (hqc : DifferentiableAt ℝ qc z) (hT : DifferentiableAt ℝ T z)
    (hha : DifferentiableAt ℝ ha (T z)) (hhv : DifferentiableAt ℝ hv (T z))
    (hhl : DifferentiableAt ℝ hl (T z)) :
    material v (mixtureEnthalpy qa qv qc T ha hv hl) z =
      mixtureHeatCapacity qa qv qc T ha hv hl z * material v T z +
      ha (T z) * material v qa z + hv (T z) * material v qv z +
      hl (T z) * material v qc z := by
  have da : DifferentiableAt ℝ (fun y => ha (T y)) z := hha.comp z hT
  have dv : DifferentiableAt ℝ (fun y => hv (T y)) z := hhv.comp z hT
  have dl : DifferentiableAt ℝ (fun y => hl (T y)) z := hhl.comp z hT
  unfold mixtureEnthalpy
  rw [material_add v _ _ z ((hqa.mul da).add (hqv.mul dv)) (hqc.mul dl),
    material_add v _ _ z (hqa.mul da) (hqv.mul dv),
    material_mul v _ _ z hqa da, material_mul v _ _ z hqv dv,
    material_mul v _ _ z hqc dl,
    material_comp v T ha z hT hha, material_comp v T hv z hT hhv,
    material_comp v T hl z hT hhl]
  unfold mixtureHeatCapacity
  ring

-- D1 implies the undivided identity even at rho=0. No inverse is used.
theorem species_enthalpy_balance
    (v : Velocity) (rho qa qv qc T : Field) (ha hv hl : ℝ → ℝ)
    (z : Event) (m : ℝ)
    (hr : DifferentiableAt ℝ rho z) (hqa : DifferentiableAt ℝ qa z)
    (hqv : DifferentiableAt ℝ qv z) (hqc : DifferentiableAt ℝ qc z)
    (hT : DifferentiableAt ℝ T z)
    (hvel : ∀ i, DifferentiableAt ℝ (v i) z)
    (hha : DifferentiableAt ℝ ha (T z)) (hhv : DifferentiableAt ℝ hv (T z))
    (hhl : DifferentiableAt ℝ hl (T z))
    (partition : ∀ y, qa y + qv y + qc y = 1)
    (air : conservative v (fun y => rho y * qa y) z = 0)
    (vapour : conservative v (fun y => rho y * qv y) z = -m)
    (liquid : conservative v (fun y => rho y * qc y) z = m) :
    rho z * material v (mixtureEnthalpy qa qv qc T ha hv hl) z =
      rho z * mixtureHeatCapacity qa qv qc T ha hv hl z * material v T z -
      latentHeat hv hl (T z) * m := by
  have mass := total_mass_of_species v rho qa qv qc z m hr hqa hqv hqc hvel
    partition air vapour liquid
  have da := conservative_product v rho qa z hr hqa hvel
  have dv := conservative_product v rho qv z hr hqv hvel
  have dl := conservative_product v rho qc z hr hqc hvel
  rw [mass, air, mul_zero, zero_add] at da
  rw [mass, vapour, mul_zero, zero_add] at dv
  rw [mass, liquid, mul_zero, zero_add] at dl
  rw [mixture_material_chain v qa qv qc T ha hv hl z hqa hqv hqc hT hha hhv hhl]
  calc
    _ = rho z * mixtureHeatCapacity qa qv qc T ha hv hl z * material v T z +
        ha (T z) * (rho z * material v qa z) +
        hv (T z) * (rho z * material v qv z) +
        hl (T z) * (rho z * material v qc z) := by ring
    _ = _ := by rw [← da, ← dv, ← dl]; unfold latentHeat; ring

-- Physical density domain. No positivity or division of c_p or L is needed.
theorem species_enthalpy_divided
    (v : Velocity) (rho qa qv qc T : Field) (ha hv hl : ℝ → ℝ)
    (z : Event) (m : ℝ)
    (hr : DifferentiableAt ℝ rho z) (hqa : DifferentiableAt ℝ qa z)
    (hqv : DifferentiableAt ℝ qv z) (hqc : DifferentiableAt ℝ qc z)
    (hT : DifferentiableAt ℝ T z)
    (hvel : ∀ i, DifferentiableAt ℝ (v i) z)
    (hha : DifferentiableAt ℝ ha (T z)) (hhv : DifferentiableAt ℝ hv (T z))
    (hhl : DifferentiableAt ℝ hl (T z)) (hpos : 0 < rho z)
    (partition : ∀ y, qa y + qv y + qc y = 1)
    (air : conservative v (fun y => rho y * qa y) z = 0)
    (vapour : conservative v (fun y => rho y * qv y) z = -m)
    (liquid : conservative v (fun y => rho y * qc y) z = m) :
    material v (mixtureEnthalpy qa qv qc T ha hv hl) z =
      mixtureHeatCapacity qa qv qc T ha hv hl z * material v T z -
      latentHeat hv hl (T z) * (m / rho z) := by
  apply mul_left_cancel₀ (ne_of_gt hpos)
  rw [species_enthalpy_balance v rho qa qv qc T ha hv hl z m
    hr hqa hqv hqc hT hvel hha hhv hhl partition air vapour liquid]
  field_simp
  ring

end
end EnincaVortex.EnthalpyTransport
````
