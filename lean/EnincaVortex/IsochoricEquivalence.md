# EnincaVortex/IsochoricEquivalence — source et preuves en Markdown

[Source Lean](IsochoricEquivalence.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `86afc606d49d81cdb8b0c53b194d1e2391fe1131677f0e881e86609a20dfe72c`.
- Déclarations de ce fichier dans le catalogue : **12**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaVortex.IsochoricEquivalence.energy_from_mixture`
- `EnincaVortex.IsochoricEquivalence.physical_coefficients_positive`
- `EnincaVortex.IsochoricEquivalence.energy_hasDerivAt`
- `EnincaVortex.IsochoricEquivalence.energy_temperature_iff`
- `EnincaVortex.IsochoricEquivalence.pressure_hasDerivAt`
- `EnincaVortex.IsochoricEquivalence.pressure_rate_from_energy`
- `EnincaVortex.IsochoricEquivalence.rates_from_energy`
- `EnincaVortex.IsochoricEquivalence.zero_capacity_compatibility`
- `EnincaVortex.IsochoricEquivalence.no_conversion_rates`
- `EnincaVortex.IsochoricEquivalence.compensated_rates_negative`
- `EnincaVortex.IsochoricEquivalence.heating_pressure_decrease_witness`
- `EnincaVortex.IsochoricEquivalence.positive_rates_iff`

## Portée enregistrée

Exact identification of fixed-reference energy with hMixture-R\*T. Constant weighted reference b=(1-qt)\*ba+qt\*bv; no assumption about the published solver.

For ca\>Ra\>0,c\>Rv\>0,0\<=q\<=qt\<1, both C and R are positive; reuses CaloricPhase.constant\_capacities\_positive at constant L. No invariant-domain dynamics.

Actual temporal derivative of e(q(t),T(t)) for differentiable real q,T, all coefficients and b constant. C\*theta+(Rv\*T-L)\*sigma; no balance assumed.

Equivalence of HasDerivAt energy (-chi\*L\*sigma) with I2 given actual q and T derivatives. Valid without C!=0; no energy or temperature equation presumed in deriving the equivalence.

Actual pressure derivative from p=rho\*(R0-Rv\*q)\*T, with constant density and differentiable q,T. No constant-pressure constraint.

Energy balance implies undivided C\*pprime=rho\*(R\*(1-chi)\*L-Rv\*T\*(B+R0))\*sigma. All real coefficients, no inversion and no spatial gradient.

Explicit temperature and pressure rates from energy balance only under C!=0. No claim about totalized inverse at zero or fluid existence.

At C=0, energy balance is equivalent to ((1-chi)\*L-Rv\*T)\*sigma=0; no division, unique temperature rate or divergence is inferred.

With sigma=0, zero energy derivative and C!=0, temperature and pressure derivatives vanish. Applies to dry/vapour-only cell, not to existence of an ingestion vortex.

For compensated chi=1 and rho,Rv,T,sigma,C,R\>0, temperature and pressure derivatives are negative at the point. Artificial heat extraction, no empirical or velocity claim.

Exact affine tangent paths at one admissible synthetic state: qprime=1/8,Tprime=72/169,eprime=0,pprime=-32/169. Energy balance at one point only, not an interval solution; no numerical simulation.

For actual q,T derivatives and the fixed-reference energy balance, C\>0,rho\>0,sigma\>0 give distinct necessary and sufficient criteria for positive temperature and pressure rates. No interval solution, density response, spatial pressure gradient or velocity conclusion.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaVortex.CaloricPhase

/-!
EV-OBL004-CAL S5 test 3, differential sublot EV-E022/I2.
Direct source: ev-source-ev006-isochoric-v1, S1-S2, I1-I2.
Fixed phase references and constant L, heat capacities, total water and density.
The energy is h_mix - R*T, not the literal e=cv*T of Kelleners (6.4).
The real scalar derivatives below neither construct a fluid solution nor prove
an effect on vortex speed. See ISOCHORIC-EQUIVALENCE-E022.md for domains.
-/
namespace EnincaVortex.IsochoricEquivalence

noncomputable section

def capacity (B Rv q : ℝ) : ℝ := B + Rv * q

def gasConstant (R0 Rv q : ℝ) : ℝ := R0 - Rv * q

def energy (B Rv L b q T : ℝ) : ℝ := capacity B Rv q * T + b - L * q

def pressure (rho R0 Rv q T : ℝ) : ℝ := rho * gasConstant R0 Rv q * T

-- b is the fixed weighted reference; qt is fixed during differentiation.
theorem energy_from_mixture (ca c Ra Rv qt ba bv L q T : ℝ) :
    energy ((1 - qt) * (ca - Ra) + qt * (c - Rv)) Rv L
        ((1 - qt) * ba + qt * bv) q T =
      CaloricPhase.hMixture ca c ba bv T qt L q -
        gasConstant ((1 - qt) * Ra + qt * Rv) Rv q * T := by
  unfold energy capacity gasConstant CaloricPhase.hMixture
  ring

theorem physical_coefficients_positive (ca c Ra Rv qt q : ℝ)
    (ha : Ra < ca) (hv : Rv < c) (hRa : 0 < Ra) (hRv : 0 < Rv)
    (hq : 0 ≤ q) (hqt : q ≤ qt) (ht : qt < 1) :
    0 < capacity ((1 - qt) * (ca - Ra) + qt * (c - Rv)) Rv q ∧
    0 < gasConstant ((1 - qt) * Ra + qt * Rv) Rv q := by
  obtain ⟨_, hC, hR⟩ := CaloricPhase.constant_capacities_positive
    ca c Ra Rv qt q ha hv hRa hRv hq hqt ht
  have hce : capacity ((1 - qt) * (ca - Ra) + qt * (c - Rv)) Rv q =
      CaloricPhase.cvLiteral (ca - Ra) (c - Rv) c qt 0 q := by
    unfold capacity CaloricPhase.cvLiteral
    ring
  have hre : gasConstant ((1 - qt) * Ra + qt * Rv) Rv q =
      CaloricPhase.gasConstant ca c (ca - Ra) (c - Rv) qt 0 q := by
    unfold gasConstant CaloricPhase.gasConstant CaloricPhase.cpLiteral
      CaloricPhase.cvLiteral
    ring
  exact ⟨hce.symm ▸ hC, hre.symm ▸ hR⟩

theorem energy_hasDerivAt (B Rv L b t sigma theta : ℝ) (q T : ℝ → ℝ)
    (hq : HasDerivAt q sigma t) (hT : HasDerivAt T theta t) :
    HasDerivAt (fun s => energy B Rv L b (q s) (T s))
      (capacity B Rv (q t) * theta + (Rv * T t - L) * sigma) t := by
  unfold energy capacity
  convert ((((hq.const_mul Rv).const_add B).mul hT).add_const b).sub
    (hq.const_mul L) using 1
  ring

-- No nonzero-capacity premise is needed for this undivided equivalence.
theorem energy_temperature_iff (B Rv L b chi t sigma theta : ℝ) (q T : ℝ → ℝ)
    (hq : HasDerivAt q sigma t) (hT : HasDerivAt T theta t) :
    HasDerivAt (fun s => energy B Rv L b (q s) (T s)) (-chi * L * sigma) t ↔
      capacity B Rv (q t) * theta = ((1 - chi) * L - Rv * T t) * sigma := by
  have he := energy_hasDerivAt B Rv L b t sigma theta q T hq hT
  constructor
  · intro hb
    have hu := he.unique hb
    nlinarith only [hu]
  · intro hb
    convert he using 1
    nlinarith only [hb]

theorem pressure_hasDerivAt (rho R0 Rv t sigma theta : ℝ) (q T : ℝ → ℝ)
    (hq : HasDerivAt q sigma t) (hT : HasDerivAt T theta t) :
    HasDerivAt (fun s => pressure rho R0 Rv (q s) (T s))
      (rho * (gasConstant R0 Rv (q t) * theta - Rv * T t * sigma)) t := by
  unfold pressure gasConstant
  convert (((hq.const_mul Rv).const_sub R0).const_mul rho).mul hT using 1
  ring

-- Pressure is diagnosed by the equation of state, not held constant.
theorem pressure_rate_from_energy (B Rv L b rho R0 chi t sigma theta : ℝ)
    (q T : ℝ → ℝ) (hq : HasDerivAt q sigma t) (hT : HasDerivAt T theta t)
    (he : HasDerivAt (fun s => energy B Rv L b (q s) (T s))
      (-chi * L * sigma) t) :
    capacity B Rv (q t) * deriv (fun s => pressure rho R0 Rv (q s) (T s)) t =
      rho * (gasConstant R0 Rv (q t) * ((1 - chi) * L) -
        Rv * T t * (B + R0)) * sigma := by
  have hb := (energy_temperature_iff B Rv L b chi t sigma theta q T hq hT).mp he
  rw [(pressure_hasDerivAt rho R0 Rv t sigma theta q T hq hT).deriv]
  calc
    capacity B Rv (q t) *
        (rho * (gasConstant R0 Rv (q t) * theta - Rv * T t * sigma)) =
      rho * (gasConstant R0 Rv (q t) * (capacity B Rv (q t) * theta) -
        capacity B Rv (q t) * Rv * T t * sigma) := by ring
    _ = _ := by rw [hb]; unfold capacity gasConstant; ring

theorem rates_from_energy (B Rv L b rho R0 chi t sigma theta : ℝ)
    (q T : ℝ → ℝ) (hq : HasDerivAt q sigma t) (hT : HasDerivAt T theta t)
    (he : HasDerivAt (fun s => energy B Rv L b (q s) (T s))
      (-chi * L * sigma) t) (hC : capacity B Rv (q t) ≠ 0) :
    theta = ((1 - chi) * L - Rv * T t) * sigma / capacity B Rv (q t) ∧
    deriv (fun s => pressure rho R0 Rv (q s) (T s)) t =
      rho * (gasConstant R0 Rv (q t) * ((1 - chi) * L) -
        Rv * T t * (B + R0)) * sigma / capacity B Rv (q t) := by
  constructor
  · apply (eq_div_iff hC).mpr
    simpa [mul_comm] using
      (energy_temperature_iff B Rv L b chi t sigma theta q T hq hT).mp he
  · apply (eq_div_iff hC).mpr
    simpa [mul_comm] using
      pressure_rate_from_energy B Rv L b rho R0 chi t sigma theta q T hq hT he

-- Distinct local sign criteria; condensation need not raise pressure.
-- Source: ISOCHORIC-EQUIVALENCE-E022-CONSOLIDATION.md S1, J6.
theorem positive_rates_iff (B Rv L b rho R0 chi t sigma theta : ℝ)
    (q T : ℝ → ℝ) (hq : HasDerivAt q sigma t) (hT : HasDerivAt T theta t)
    (he : HasDerivAt (fun s => energy B Rv L b (q s) (T s))
      (-chi * L * sigma) t) (hC : 0 < capacity B Rv (q t))
    (hrho : 0 < rho) (hs : 0 < sigma) :
    (0 < theta ↔ Rv * T t < (1 - chi) * L) ∧
    (0 < deriv (fun s => pressure rho R0 Rv (q s) (T s)) t ↔
      Rv * T t * (B + R0) < gasConstant R0 Rv (q t) * ((1 - chi) * L)) := by
  obtain ⟨htr, hpr⟩ := rates_from_energy B Rv L b rho R0 chi t sigma theta
    q T hq hT he (ne_of_gt hC)
  rw [htr, hpr]
  constructor
  · rw [div_pos_iff_of_pos_right hC, mul_pos_iff_of_pos_right hs, sub_pos]
  · rw [div_pos_iff_of_pos_right hC, mul_pos_iff_of_pos_right hs,
      mul_pos_iff_of_pos_left hrho, sub_pos]

-- At C=0 this is a compatibility constraint, not a division or divergence.
theorem zero_capacity_compatibility (B Rv L b chi t sigma theta : ℝ)
    (q T : ℝ → ℝ) (hq : HasDerivAt q sigma t) (hT : HasDerivAt T theta t)
    (hC : capacity B Rv (q t) = 0) :
    HasDerivAt (fun s => energy B Rv L b (q s) (T s)) (-chi * L * sigma) t ↔
      ((1 - chi) * L - Rv * T t) * sigma = 0 := by
  rw [energy_temperature_iff B Rv L b chi t sigma theta q T hq hT, hC, zero_mul]
  exact eq_comm

-- Includes dry A and vapour-only B; no existence of a vortex is implied.
theorem no_conversion_rates (B Rv L b rho R0 chi t theta : ℝ) (q T : ℝ → ℝ)
    (hq : HasDerivAt q 0 t) (hT : HasDerivAt T theta t)
    (he : HasDerivAt (fun s => energy B Rv L b (q s) (T s)) 0 t)
    (hC : capacity B Rv (q t) ≠ 0) :
    theta = 0 ∧ deriv (fun s => pressure rho R0 Rv (q s) (T s)) t = 0 := by
  have he' : HasDerivAt (fun s => energy B Rv L b (q s) (T s))
      (-chi * L * 0) t := by simpa using he
  simpa using rates_from_energy B Rv L b rho R0 chi t 0 theta q T hq hT he' hC

-- Under the compensated contract C, condensation lowers both T and p locally.
theorem compensated_rates_negative (B Rv L b rho R0 t sigma theta : ℝ)
    (q T : ℝ → ℝ) (hq : HasDerivAt q sigma t) (hT : HasDerivAt T theta t)
    (he : HasDerivAt (fun s => energy B Rv L b (q s) (T s)) (-L * sigma) t)
    (hC : 0 < capacity B Rv (q t)) (hR : 0 < gasConstant R0 Rv (q t))
    (hrho : 0 < rho) (hRv : 0 < Rv) (hTemp : 0 < T t) (hs : 0 < sigma) :
    theta < 0 ∧ deriv (fun s => pressure rho R0 Rv (q s) (T s)) t < 0 := by
  have he' : HasDerivAt (fun s => energy B Rv L b (q s) (T s))
      (-1 * L * sigma) t := by simpa using he
  have hb := (energy_temperature_iff B Rv L b 1 t sigma theta q T hq hT).mp he'
  have hprod : 0 < Rv * T t * sigma := mul_pos (mul_pos hRv hTemp) hs
  have htheta : theta < 0 := by nlinarith [hb]
  refine ⟨htheta, ?_⟩
  rw [(pressure_hasDerivAt rho R0 Rv t sigma theta q T hq hT).deriv]
  have hneg := mul_neg_of_pos_of_neg hR htheta
  exact mul_neg_of_pos_of_neg hrho (by linarith only [hneg, hprod])

-- Tangent paths at one admissible state of the synthetic D fixture.
-- They satisfy energy balance at t=0 only; no interval solution is asserted.
theorem heating_pressure_decrease_witness :
    let q : ℝ → ℝ := fun s => 1 / 8 + (1 / 8) * s
    let T : ℝ → ℝ := fun s => 32 / 13 + (72 / 169) * s
    HasDerivAt q (1 / 8) 0 ∧ HasDerivAt T (72 / 169) 0 ∧
    HasDerivAt (fun s => energy 3 2 16 0 (q s) (T s)) 0 0 ∧
    HasDerivAt (fun s => pressure 1 (5 / 4) 2 (q s) (T s)) (-32 / 169) 0 ∧
    0 < q 0 ∧ q 0 < 1 / 4 ∧ 0 < T 0 ∧
    0 < capacity 3 2 (q 0) ∧ 0 < gasConstant (5 / 4) 2 (q 0) := by
  dsimp only
  have hq : HasDerivAt (fun s : ℝ => 1 / 8 + (1 / 8) * s) (1 / 8) 0 := by
    simpa only [mul_one] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 8 : ℝ)).const_add (1 / 8 : ℝ)
  have hT : HasDerivAt (fun s : ℝ => 32 / 13 + (72 / 169) * s) (72 / 169) 0 := by
    simpa only [mul_one] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (72 / 169 : ℝ)).const_add (32 / 13 : ℝ)
  refine ⟨hq, hT, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num [capacity], by norm_num [gasConstant]⟩
  · convert energy_hasDerivAt 3 2 16 0 0 (1 / 8) (72 / 169) _ _ hq hT using 1
    norm_num [capacity]
  · convert pressure_hasDerivAt 1 (5 / 4) 2 0 (1 / 8) (72 / 169) _ _ hq hT using 1
    norm_num [gasConstant]

end
end EnincaVortex.IsochoricEquivalence
````
