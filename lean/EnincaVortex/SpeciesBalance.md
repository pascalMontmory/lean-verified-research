# EnincaVortex/SpeciesBalance — source et preuves en Markdown

[Source Lean](SpeciesBalance.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `1b0c80c648b045d92dcf847a7ab143e3795eb9eb30f992b6d6dd19f772ce6689`.
- Déclarations de ce fichier dans le catalogue : **16**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `EnincaVortex.SpeciesBalance.partial_mul`
- `EnincaVortex.SpeciesBalance.partial_add`
- `EnincaVortex.SpeciesBalance.material_add`
- `EnincaVortex.SpeciesBalance.conservative_eq_material`
- `EnincaVortex.SpeciesBalance.conservative_product`
- `EnincaVortex.SpeciesBalance.conservative_add`
- `EnincaVortex.SpeciesBalance.total_mass_of_species`
- `EnincaVortex.SpeciesBalance.fraction_of_conservative`
- `EnincaVortex.SpeciesBalance.water_and_liquid`
- `EnincaVortex.SpeciesBalance.species_balances_imply_fraction_rates`
- `EnincaVortex.SpeciesBalance.vacuum_source_zero`
- `EnincaVortex.SpeciesBalance.rate_signs`
- `EnincaVortex.SpeciesBalance.zero_velocity_affine`
- `EnincaVortex.SpeciesBalance.affine_species_witness`
- `EnincaVortex.SpeciesBalance.boundary_exit`
- `EnincaVortex.SpeciesBalance.vacuum_arbitrary_rate`

## Portée enregistrée

DifferentiableAt f,g at z: actual Cartesian partial derivative of a product.

DifferentiableAt f,g at z: actual Cartesian partial derivative of a sum.

DifferentiableAt f,g at z: D\_v(f+g)=D\_v f+D\_v g.

DifferentiableAt f and all velocity components: C\_v f=D\_v f+f div v.

DifferentiableAt rho,q,v at z: C\_v(rho\*q)=q\*C\_v rho+rho\*D\_v q.

DifferentiableAt f,g,v at z and shared velocity: C\_v(f+g)=C\_v f+C\_v g.

DifferentiableAt rho,qa,qv,qc,v; global defining partition qa+qv+qc=1; D1 sources 0,-m,m imply total mass balance. No density positivity needed.

Differentiability, rho(z)≠0, total mass balance and species source s imply D\_v q=s/rho. No fraction bounds required.

Differentiability, rho(z)\>0, mass balance and vapour/liquid sources -m,m imply D\_v(qv+qc)=0 and D\_v qc=m/rho.

Differentiability, rho(z)\>0, defining partition qa+qv+qc=1 and three D1 balances imply total mass balance, D\_v qa=0, D\_v(qv+qc)=0 and D\_v qc=m/rho. No conclusions assumed.

Under differentiability, rho(z)=0, mass balance and species balance, source s=0; does not determine fraction derivative.

For rho\>0, m/rho has exactly the sign and zero set of m; no fluid speed conclusion.

Actual Frechet differentiation of q=c+m\*t at zero velocity: conservative and material derivatives equal m.

rho=1, v=0: affine qa=1-qt,qv=qt-c-m\*t,qc=c+m\*t satisfy D1 and normalization, without fraction positivity claims.

For t\>0, qc=-t exits the lower face and qc=qt+t exits the upper face, with boundary initial values. Combined with affine\_species\_witness refutes invariance from initial bounds and D1 alone.

rho=0,v=0,q=c+m\*t: mass and species balances vanish while material derivative is arbitrary m; not physically defined vacuum fractions.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
EV-PROOF001 / EV-E008, candidate on 76d59546ea8d87b6c6f3975fa2313e1b7496a7e3.
Source: ev-source-ev004-energy-closure-v1, ENERGY-CLOSURE-EV004.md S2, D1
and its consequence. This is a local classical Cartesian calculation in 3D.
Coordinate 0 is time, 1--3 space. All derivatives are actual Frechet derivatives.
One common velocity; no species diffusion, slip, deposition or external mass.
The conservative balances are model premises, not empirically established here.
No existence of a PDE solution, global fraction invariance or speed effect follows.
-/
namespace EnincaVortex.SpeciesBalance

noncomputable section

abbrev Event := Fin 4 → ℝ
abbrev Field := Event → ℝ
abbrev Velocity := Fin 3 → Field

def coordDeriv (f : Field) (z : Event) (i : Fin 4) : ℝ :=
  fderiv ℝ f z (Pi.single i 1)

def material (v : Velocity) (f : Field) (z : Event) : ℝ :=
  coordDeriv f z 0 + v 0 z * coordDeriv f z 1 +
    v 1 z * coordDeriv f z 2 + v 2 z * coordDeriv f z 3

def conservative (v : Velocity) (f : Field) (z : Event) : ℝ :=
  coordDeriv f z 0 + coordDeriv (fun y => f y * v 0 y) z 1 +
    coordDeriv (fun y => f y * v 1 y) z 2 +
    coordDeriv (fun y => f y * v 2 y) z 3

-- D1: product rule proved from Mathlib differentiation, not assumed as an axiom.
theorem partial_mul (f g : Field) (z : Event) (i : Fin 4)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordDeriv (fun y => f y * g y) z i =
      f z * coordDeriv g z i + g z * coordDeriv f z i := by
  simp [coordDeriv, fderiv_mul hf hg]

theorem partial_add (f g : Field) (z : Event) (i : Fin 4)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordDeriv (fun y => f y + g y) z i = coordDeriv f z i + coordDeriv g z i := by
  simp [coordDeriv, fderiv_add hf hg]

theorem material_add (v : Velocity) (f g : Field) (z : Event)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    material v (fun y => f y + g y) z = material v f z + material v g z := by
  simp only [material, partial_add f g z _ hf hg]
  ring

theorem conservative_eq_material (v : Velocity) (f : Field) (z : Event)
    (hf : DifferentiableAt ℝ f z)
    (hv : ∀ i, DifferentiableAt ℝ (v i) z) :
    conservative v f z = material v f z +
      f z * (coordDeriv (v 0) z 1 + coordDeriv (v 1) z 2 + coordDeriv (v 2) z 3) := by
  simp only [conservative, material, partial_mul f (v _) z _ hf (hv _)]
  ring

theorem conservative_product (v : Velocity) (rho q : Field) (z : Event)
    (hr : DifferentiableAt ℝ rho z) (hq : DifferentiableAt ℝ q z)
    (hv : ∀ i, DifferentiableAt ℝ (v i) z) :
    conservative v (fun y => rho y * q y) z =
      q z * conservative v rho z + rho z * material v q z := by
  rw [conservative_eq_material v _ z (hr.mul hq) hv,
    conservative_eq_material v rho z hr hv]
  simp only [material, partial_mul rho q z _ hr hq]
  ring

theorem conservative_add (v : Velocity) (f g : Field) (z : Event)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hv : ∀ i, DifferentiableAt ℝ (v i) z) :
    conservative v (fun y => f y + g y) z =
      conservative v f z + conservative v g z := by
  rw [conservative_eq_material v _ z (hf.add hg) hv,
    conservative_eq_material v f z hf hv, conservative_eq_material v g z hg hv,
    material_add v f g z hf hg]
  ring

-- Normalization is a definition of mass fractions, not a dynamic invariant.
theorem total_mass_of_species (v : Velocity) (rho qa qv qc : Field) (z : Event)
    (m : ℝ) (hr : DifferentiableAt ℝ rho z)
    (ha : DifferentiableAt ℝ qa z) (hh : DifferentiableAt ℝ qv z)
    (hc : DifferentiableAt ℝ qc z) (hv : ∀ i, DifferentiableAt ℝ (v i) z)
    (partition : ∀ y, qa y + qv y + qc y = 1)
    (air : conservative v (fun y => rho y * qa y) z = 0)
    (vapour : conservative v (fun y => rho y * qv y) z = -m)
    (liquid : conservative v (fun y => rho y * qc y) z = m) :
    conservative v rho z = 0 := by
  have heq : (fun y => (rho y * qa y + rho y * qv y) + rho y * qc y) = rho := by
    funext y
    calc
      _ = rho y * (qa y + qv y + qc y) := by ring
      _ = rho y := by rw [partition y, mul_one]
  have h := conservative_add v (fun y => rho y * qa y + rho y * qv y)
    (fun y => rho y * qc y) z ((hr.mul ha).add (hr.mul hh)) (hr.mul hc) hv
  rw [heq, conservative_add v _ _ z (hr.mul ha) (hr.mul hh) hv,
    air, vapour, liquid] at h
  linarith

-- Main cancellation. The density need only be nonzero algebraically.
theorem fraction_of_conservative (v : Velocity) (rho q : Field) (z : Event)
    (s : ℝ) (hr : DifferentiableAt ℝ rho z) (hq : DifferentiableAt ℝ q z)
    (hv : ∀ i, DifferentiableAt ℝ (v i) z) (hne : rho z ≠ 0)
    (mass : conservative v rho z = 0)
    (species : conservative v (fun y => rho y * q y) z = s) :
    material v q z = s / rho z := by
  have h := conservative_product v rho q z hr hq hv
  rw [mass, species] at h
  apply (eq_div_iff hne).2
  nlinarith [h]

-- q_t is defined as q_v+q_c, not assumed to be materially conserved.
theorem water_and_liquid (v : Velocity) (rho qv qc : Field) (z : Event)
    (m : ℝ) (hr : DifferentiableAt ℝ rho z)
    (hqv : DifferentiableAt ℝ qv z) (hqc : DifferentiableAt ℝ qc z)
    (hv : ∀ i, DifferentiableAt ℝ (v i) z) (hpos : 0 < rho z)
    (mass : conservative v rho z = 0)
    (vapour : conservative v (fun y => rho y * qv y) z = -m)
    (liquid : conservative v (fun y => rho y * qc y) z = m) :
    material v (fun y => qv y + qc y) z = 0 ∧
      material v qc z = m / rho z := by
  have hc := fraction_of_conservative v rho qc z m hr hqc hv (ne_of_gt hpos) mass liquid
  have hh := fraction_of_conservative v rho qv z (-m) hr hqv hv
    (ne_of_gt hpos) mass vapour
  constructor
  · rw [material_add v qv qc z hqv hqc, hc, hh, neg_div]
    ring
  · exact hc

-- Complete D1 consequence: the mass balance is derived, not a hidden conclusion.
theorem species_balances_imply_fraction_rates
    (v : Velocity) (rho qa qv qc : Field) (z : Event) (m : ℝ)
    (hr : DifferentiableAt ℝ rho z) (ha : DifferentiableAt ℝ qa z)
    (hh : DifferentiableAt ℝ qv z) (hc : DifferentiableAt ℝ qc z)
    (hv : ∀ i, DifferentiableAt ℝ (v i) z) (hpos : 0 < rho z)
    (partition : ∀ y, qa y + qv y + qc y = 1)
    (air : conservative v (fun y => rho y * qa y) z = 0)
    (vapour : conservative v (fun y => rho y * qv y) z = -m)
    (liquid : conservative v (fun y => rho y * qc y) z = m) :
    conservative v rho z = 0 ∧ material v qa z = 0 ∧
      material v (fun y => qv y + qc y) z = 0 ∧ material v qc z = m / rho z := by
  have hm := total_mass_of_species v rho qa qv qc z m hr ha hh hc hv
    partition air vapour liquid
  have hqa := fraction_of_conservative v rho qa z 0 hr ha hv (ne_of_gt hpos) hm air
  exact ⟨hm, by simpa using hqa,
    water_and_liquid v rho qv qc z m hr hh hc hv hpos hm vapour liquid⟩

-- Vacuum is a loss of information: zero source, no determination of D_t q.
theorem vacuum_source_zero (v : Velocity) (rho q : Field) (z : Event)
    (s : ℝ) (hr : DifferentiableAt ℝ rho z) (hq : DifferentiableAt ℝ q z)
    (hv : ∀ i, DifferentiableAt ℝ (v i) z) (hz : rho z = 0)
    (mass : conservative v rho z = 0)
    (species : conservative v (fun y => rho y * q y) z = s) : s = 0 := by
  have h := conservative_product v rho q z hr hq hv
  rw [mass, hz, species] at h
  linarith

-- A scalar rate sign is not a statement about velocity or vorticity.
theorem rate_signs (rho m : ℝ) (hpos : 0 < rho) :
    (0 < m / rho ↔ 0 < m) ∧ (m / rho < 0 ↔ m < 0) ∧
      (m / rho = 0 ↔ m = 0) := by
  constructor
  · exact div_pos_iff_of_pos_right hpos
  constructor
  · simpa using (div_lt_iff hpos : m / rho < 0 ↔ m < 0 * rho)
  · simp [div_eq_zero_iff, ne_of_gt hpos]

-- Exact smooth test family; not water kinetics or a coupled flow solution.
def affineFraction (c m : ℝ) : Field := fun z => c + m * z 0

theorem zero_velocity_affine (c m : ℝ) (z : Event) :
    conservative (fun _ _ => 0) (affineFraction c m) z = m ∧
      material (fun _ _ => 0) (affineFraction c m) z = m := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) z).const_mul m).const_add c
  change HasFDerivAt (affineFraction c m) _ z at hd
  simp [conservative, material, coordDeriv, hd.fderiv]

theorem affine_species_witness (qt c m : ℝ) (z : Event) :
    conservative (fun _ _ => 0) (affineFraction (1 - qt) 0) z = 0 ∧
    conservative (fun _ _ => 0) (affineFraction (qt - c) (-m)) z = -m ∧
    conservative (fun _ _ => 0) (affineFraction c m) z = m ∧
    affineFraction (1 - qt) 0 z + affineFraction (qt - c) (-m) z +
      affineFraction c m z = 1 := by
  refine ⟨(zero_velocity_affine _ _ _).1, (zero_velocity_affine _ _ _).1,
    (zero_velocity_affine _ _ _).1, ?_⟩
  simp only [affineFraction]
  ring

-- With rho=1 these are D1 solutions; initial bounds alone do not ensure invariance.
theorem boundary_exit (qt t : ℝ) (ht : 0 < t) :
    affineFraction 0 (-1) 0 = 0 ∧
    affineFraction 0 (-1) (Pi.single 0 t) < 0 ∧
    affineFraction qt 1 0 = qt ∧
    qt < affineFraction qt 1 (Pi.single 0 t) := by
  simp [affineFraction, ht]

-- rho=0 makes every species density zero even with arbitrary fraction derivative.
theorem vacuum_arbitrary_rate (c m : ℝ) (z : Event) :
    conservative (fun _ _ => 0) (fun _ => 0) z = 0 ∧
    conservative (fun _ _ => 0) (fun y => (0 : ℝ) * affineFraction c m y) z = 0 ∧
    material (fun _ _ => 0) (affineFraction c m) z = m := by
  refine ⟨?_, ?_, (zero_velocity_affine c m z).2⟩ <;>
    simp [conservative, coordDeriv]

end
end EnincaVortex.SpeciesBalance
````
