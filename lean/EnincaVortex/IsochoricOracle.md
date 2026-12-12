# EnincaVortex/IsochoricOracle — source et preuves en Markdown

[Source Lean](IsochoricOracle.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `0fdc833b9fbb2d98f5af7f6ef42f59e41d4cddc0d6f118e71d02903103931600`.
- Déclarations de ce fichier dans le catalogue : **13**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaVortex.IsochoricOracle.phase_hasDerivAt`
- `EnincaVortex.IsochoricOracle.integratedEnergy_hasDerivAt`
- `EnincaVortex.IsochoricOracle.energy_reconstruction`
- `EnincaVortex.IsochoricOracle.temperature_initial`
- `EnincaVortex.IsochoricOracle.temperature_hasDerivAt`
- `EnincaVortex.IsochoricOracle.oracle_energy_balance`
- `EnincaVortex.IsochoricOracle.affine_of_constant_derivative`
- `EnincaVortex.IsochoricOracle.solution_unique_on_interval`
- `EnincaVortex.IsochoricOracle.no_conversion`
- `EnincaVortex.IsochoricOracle.zero_capacity_reconstruction`
- `EnincaVortex.IsochoricOracle.synthetic_bounds`
- `EnincaVortex.IsochoricOracle.synthetic_endpoints`
- `EnincaVortex.IsochoricOracle.synthetic_solution`

## Portée enregistrée

qstar has actual real derivative sigma; constant real q0 and sigma.

estar has actual real derivative -chi\*L\*sigma; constant real coefficients.

Reconstructed fixed-reference energy equals estar when C(qstar)!=0; no physical validation.

Tstar(0)=T0 when e0=C(q0)\*T0-L\*q0 and C(q0)!=0; initial compatibility is explicit.

Actual derivative of I3 equals (((1-chi)\*L-Rv\*Tstar)\*sigma)/C(qstar) at C(qstar)!=0.

Actual time derivative of the reconstructed energy is -chi\*L\*sigma at C(qstar)!=0, via the proved differential equivalence.

Public mean-value auxiliary: real f with derivative v on a convex set containing 0,t satisfies f(t)=f(0)+v\*t; derivative assumptions include endpoints.

On \[0,H\], H\>=0, actual q and energy derivatives plus their initial data imply q=qstar,T=Tstar if C(qstar)!=0 throughout. No integrated formula assumed; full derivatives at endpoints required.

When sigma=0 the quotient defining Tstar is constant, including Lean totalized zero-capacity values; physical reconstruction separately requires C!=0.

When C(q)=0 the algebraic energy relation is equivalent to e=-L\*q, independent of T; no divergence or regular continuation proved.

Synthetic C/D only, chi=0 or 1 and t in \[0,1\]: 0\<=qstar\<=1/8, 3\<=C\<=13/4, 1\<=R\<=5/4, 1\<=Tstar\<=3.

Synthetic C/D exact initial temperatures and terminal q,T,e,p from I3 and the diagnostic equation of state; no simulation.

Synthetic C/D actual phase, temperature and reconstructed-energy derivatives throughout \[0,1\]; capacity nonvanishing derived from bounds, not assumed.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaVortex.IsochoricEquivalence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
EV-E023/I3, EV-OBL004-CAL S5 test 3. Direct source:
ev-source-ev006-isochoric-v1, ISOCHORIC-CELL-EV006.md S1-S3, I1-I3,
candidate v1 (2026-12-02), internal Markdown without PDF pagination.
Constant coefficients and prescribed conversion rate; zero reference offset b.
This constructs and characterizes a scalar cell trajectory, not a fluid flow.
-/
namespace EnincaVortex.IsochoricOracle

open IsochoricEquivalence

noncomputable section

def phase (q0 sigma t : ℝ) : ℝ := q0 + sigma * t

def integratedEnergy (e0 chi L sigma t : ℝ) : ℝ := e0 - chi * L * sigma * t

def temperature (B Rv L chi q0 e0 sigma t : ℝ) : ℝ :=
  (integratedEnergy e0 chi L sigma t + L * phase q0 sigma t) /
    capacity B Rv (phase q0 sigma t)

theorem phase_hasDerivAt (q0 sigma t : ℝ) :
    HasDerivAt (phase q0 sigma) sigma t := by
  simpa [phase] using ((hasDerivAt_id t).const_mul sigma).const_add q0

theorem integratedEnergy_hasDerivAt (e0 chi L sigma t : ℝ) :
    HasDerivAt (integratedEnergy e0 chi L sigma) (-chi * L * sigma) t := by
  convert ((hasDerivAt_id t).const_mul (chi * L * sigma)).const_sub e0 using 1
  simp [integratedEnergy, neg_mul]

theorem energy_reconstruction (B Rv L chi q0 e0 sigma t : ℝ)
    (hC : capacity B Rv (phase q0 sigma t) ≠ 0) :
    energy B Rv L 0 (phase q0 sigma t) (temperature B Rv L chi q0 e0 sigma t) =
      integratedEnergy e0 chi L sigma t := by
  unfold energy temperature
  field_simp

theorem temperature_initial (B Rv L chi q0 e0 sigma T0 : ℝ)
    (hC : capacity B Rv q0 ≠ 0)
    (he0 : e0 = energy B Rv L 0 q0 T0) :
    temperature B Rv L chi q0 e0 sigma 0 = T0 := by
  simp only [temperature, integratedEnergy, phase, mul_zero, sub_zero, add_zero]
  apply (div_eq_iff hC).mpr
  rw [he0]
  unfold energy
  ring

theorem temperature_hasDerivAt (B Rv L chi q0 e0 sigma t : ℝ)
    (hC : capacity B Rv (phase q0 sigma t) ≠ 0) :
    HasDerivAt (temperature B Rv L chi q0 e0 sigma)
      (((1 - chi) * L - Rv * temperature B Rv L chi q0 e0 sigma t) * sigma /
        capacity B Rv (phase q0 sigma t)) t := by
  have hq := phase_hasDerivAt q0 sigma t
  have he := integratedEnergy_hasDerivAt e0 chi L sigma t
  have hd := ((hq.const_mul Rv).const_add B)
  have hn := he.add (hq.const_mul L)
  convert hn.div hd hC using 1
  unfold temperature capacity
  dsimp only [capacity] at hC
  field_simp
  ring

theorem oracle_energy_balance (B Rv L chi q0 e0 sigma t : ℝ)
    (hC : capacity B Rv (phase q0 sigma t) ≠ 0) :
    HasDerivAt (fun s => energy B Rv L 0 (phase q0 sigma s)
        (temperature B Rv L chi q0 e0 sigma s)) (-chi * L * sigma) t := by
  apply (energy_temperature_iff B Rv L 0 chi t sigma _ _ _
    (phase_hasDerivAt q0 sigma t)
    (temperature_hasDerivAt B Rv L chi q0 e0 sigma t hC)).mpr
  exact mul_div_cancel₀ _ hC

-- A scalar mean-value argument; no integrated solution is a premise.
theorem affine_of_constant_derivative (f : ℝ → ℝ) (s : Set ℝ) (v t : ℝ)
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (ht : t ∈ s)
    (hf : ∀ x ∈ s, HasDerivAt f v x) : f t = f 0 + v * t := by
  let g : ℝ → ℝ := fun x => f x - v * x
  have hg (x : ℝ) (hx : x ∈ s) : HasDerivWithinAt g 0 s x := by
    have h := (hf x hx).sub ((hasDerivAt_id x).const_mul v)
    simpa [g] using h.hasDerivWithinAt (s := s)
  have hb : ∀ x ∈ s, ‖(0 : ℝ)‖ ≤ (0 : ℝ) := by intros; simp
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hg hb h0 ht
  have hz : g t - g 0 = 0 := norm_eq_zero.mp (le_antisymm (by simpa using h)
    (norm_nonneg _))
  dsimp [g] at hz
  linarith only [hz]

theorem solution_unique_on_interval (B Rv L chi q0 e0 sigma H : ℝ)
    (q T : ℝ → ℝ) (hH : 0 ≤ H) (hq0 : q 0 = q0)
    (he0 : energy B Rv L 0 (q 0) (T 0) = e0)
    (hq : ∀ t ∈ Set.Icc 0 H, HasDerivAt q sigma t)
    (he : ∀ t ∈ Set.Icc 0 H,
      HasDerivAt (fun s => energy B Rv L 0 (q s) (T s)) (-chi * L * sigma) t)
    (hC : ∀ t ∈ Set.Icc 0 H, capacity B Rv (phase q0 sigma t) ≠ 0) :
    ∀ t ∈ Set.Icc 0 H, q t = phase q0 sigma t ∧
      T t = temperature B Rv L chi q0 e0 sigma t := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 H := ⟨le_rfl, hH⟩
  have hqt := affine_of_constant_derivative q (Set.Icc 0 H) sigma t
    (convex_Icc 0 H) h0 ht hq
  have hqt' : q t = phase q0 sigma t := by simpa [hq0, phase] using hqt
  have het := affine_of_constant_derivative
    (fun s => energy B Rv L 0 (q s) (T s)) (Set.Icc 0 H) (-chi * L * sigma) t
    (convex_Icc 0 H) h0 ht he
  refine ⟨hqt', ?_⟩
  unfold temperature
  apply (eq_div_iff (hC t ht)).mpr
  dsimp only at het
  rw [he0, hqt'] at het
  unfold energy integratedEnergy at *
  nlinarith only [het]

theorem no_conversion (B Rv L chi q0 e0 t : ℝ) :
    temperature B Rv L chi q0 e0 0 t = temperature B Rv L chi q0 e0 0 0 := by
  simp [temperature, integratedEnergy, phase]

-- At zero capacity the energy equation fixes no temperature; no divergence claim.
theorem zero_capacity_reconstruction (B Rv L q e T : ℝ)
    (hC : capacity B Rv q = 0) :
    energy B Rv L 0 q T = e ↔ e = -L * q := by
  simp [energy, hC, neg_mul, eq_comm]

-- Both conversion fixtures C (chi=1) and D (chi=0), on the whole horizon.
theorem synthetic_bounds (chi t : ℝ) (hchi : chi = 0 ∨ chi = 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ phase 0 (1 / 8) t ∧ phase 0 (1 / 8) t ≤ 1 / 8 ∧
    3 ≤ capacity 3 2 (phase 0 (1 / 8) t) ∧
    capacity 3 2 (phase 0 (1 / 8) t) ≤ 13 / 4 ∧
    1 ≤ gasConstant (5 / 4) 2 (phase 0 (1 / 8) t) ∧
    gasConstant (5 / 4) 2 (phase 0 (1 / 8) t) ≤ 5 / 4 ∧
    1 ≤ temperature 3 2 16 chi 0 6 (1 / 8) t ∧
    temperature 3 2 16 chi 0 6 (1 / 8) t ≤ 3 := by
  obtain ⟨ht0, ht1⟩ := ht
  have hpos : 0 < capacity 3 2 (phase 0 (1 / 8) t) := by
    dsimp [capacity, phase]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try { dsimp [phase, capacity, gasConstant]; linarith }
  · rw [temperature, le_div_iff hpos]
    rcases hchi with rfl | rfl <;> dsimp [integratedEnergy, phase, capacity] <;> nlinarith
  · rw [temperature, div_le_iff hpos]
    rcases hchi with rfl | rfl <;> dsimp [integratedEnergy, phase, capacity] <;> nlinarith

theorem synthetic_endpoints :
    temperature 3 2 16 1 0 6 (1 / 8) 0 = 2 ∧
    temperature 3 2 16 0 0 6 (1 / 8) 0 = 2 ∧
    temperature 3 2 16 1 0 6 (1 / 8) 1 = 24 / 13 ∧
    temperature 3 2 16 0 0 6 (1 / 8) 1 = 32 / 13 ∧
    integratedEnergy 6 1 16 (1 / 8) 1 = 4 ∧
    integratedEnergy 6 0 16 (1 / 8) 1 = 6 ∧
    phase 0 (1 / 8) 1 = 1 / 8 ∧
    pressure 1 (5 / 4) 2 (phase 0 (1 / 8) 1)
      (temperature 3 2 16 1 0 6 (1 / 8) 1) = 24 / 13 ∧
    pressure 1 (5 / 4) 2 (phase 0 (1 / 8) 1)
      (temperature 3 2 16 0 0 6 (1 / 8) 1) = 32 / 13 := by
  norm_num [temperature, integratedEnergy, phase, capacity, pressure, gasConstant]

-- Positivity is proved from the fixture, rather than imposed as a solution premise.
theorem synthetic_solution (chi t : ℝ) (hchi : chi = 0 ∨ chi = 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (phase 0 (1 / 8)) (1 / 8) t ∧
    HasDerivAt (temperature 3 2 16 chi 0 6 (1 / 8))
      (((1 - chi) * 16 - 2 * temperature 3 2 16 chi 0 6 (1 / 8) t) * (1 / 8) /
        capacity 3 2 (phase 0 (1 / 8) t)) t ∧
    HasDerivAt (fun s => energy 3 2 16 0 (phase 0 (1 / 8) s)
      (temperature 3 2 16 chi 0 6 (1 / 8) s)) (-chi * 16 * (1 / 8)) t := by
  have hb := (synthetic_bounds chi t hchi ht).2.2.1
  have hC : capacity 3 2 (phase 0 (1 / 8) t) ≠ 0 := by linarith
  exact ⟨phase_hasDerivAt _ _ _, temperature_hasDerivAt _ _ _ _ _ _ _ _ hC,
    oracle_energy_balance _ _ _ _ _ _ _ _ hC⟩

end
end EnincaVortex.IsochoricOracle
````
