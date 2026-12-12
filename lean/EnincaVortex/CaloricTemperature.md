# EnincaVortex/CaloricTemperature — source et preuves en Markdown

[Source Lean](CaloricTemperature.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `c7d525cbcdf9701636d87913a67156479ceb0a252202a64ec3293b6b90d78136`.
- Déclarations de ce fichier dans le catalogue : **21**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaVortex.CaloricTemperature.capacity_reduction`
- `EnincaVortex.CaloricTemperature.capacity_hasDerivAt`
- `EnincaVortex.CaloricTemperature.energy_hasDerivAt`
- `EnincaVortex.CaloricTemperature.temperature_residual`
- `EnincaVortex.CaloricTemperature.compatibility_iff`
- `EnincaVortex.CaloricTemperature.compatibility_iff_of_pos`
- `EnincaVortex.CaloricTemperature.c2_interval_test`
- `EnincaVortex.CaloricTemperature.c2_interval_compatibility`
- `EnincaVortex.CaloricTemperature.zero_liquid_compatibility`
- `EnincaVortex.CaloricTemperature.zero_temperature_compatibility`
- `EnincaVortex.CaloricTemperature.all_liquid_capacity`
- `EnincaVortex.CaloricTemperature.all_water_capacity`
- `EnincaVortex.CaloricTemperature.zero_capacities`
- `EnincaVortex.CaloricTemperature.zero_capacity_derivative`
- `EnincaVortex.CaloricTemperature.quadratic_smooth`
- `EnincaVortex.CaloricTemperature.quadratic_deriv`
- `EnincaVortex.CaloricTemperature.quadratic_second`
- `EnincaVortex.CaloricTemperature.quadratic_nonaffine`
- `EnincaVortex.CaloricTemperature.quadratic_positive_witness`
- `EnincaVortex.CaloricTemperature.affine_derivatives`
- `EnincaVortex.CaloricTemperature.affine_test_separation`

## Portée enregistrée

Reuses literal\_reduction to express C(T)=B+q\*(cpv-cvv-deriv L T), B=(1-qt)\*cva+qt\*cvv; C defined by cvLiteral, never by deriv energy. Real parameters; no regularity needed for this expression identity.

Given HasDerivAt (deriv L) ddL T, computes HasDerivAt C (-q\*ddL) T. Constant capacities, q,qt. This local lemma alone does not establish differentiability of L; C2 wrapper supplies it for physical interpretation.

Given HasDerivAt (deriv L) ddL T, product rule proves HasDerivAt (C(T)\*T) (C(T)-q\*T\*ddL) T. No compatibility hypothesis, no division, all real parameters.

Given HasDerivAt (deriv L) ddL T, actual deriv energy T minus C(T) is -q\*T\*deriv(deriv L) T. C2 wrapper supplies the actual L derivative. Fixed composition and volume sub-contract; no energy evolution.

With the same actual second-derivative hypothesis, deriv energy=C iff q=0 or T=0 or deriv(deriv L) T=0. All real parameters, including vanishing capacities and boundary fractions.

With q\>0,T\>0 and HasDerivAt (deriv L) ddL T, compatibility iff Lsecond(T)=0. No classification of all laws on an interval, no physical causality.

ContDiffOn R 2 L (Ioo a b), T in Ioo a b: derives HasDerivAt L (deriv L T) T, actual HasDerivAt energy (C-q\*T\*Lsecond) T, and residual -q\*T\*Lsecond. No assumed compatibility; constant capacities and composition.

Under C2 on an open interval containing T and q\>0,T\>0, deriv energy=C iff deriv(deriv L) T=0. Specific volume fixed in the stated temperature-only constitutive contract.

q=0 gives HasDerivAt energy C without any regularity of L because the coefficient no longer depends on L. qt may be zero (dry) or positive (vapour); no vortex existence claim.

At T=0 and HasDerivAt (deriv L) ddL 0, actual derivative equals C. Regular real extension outside adopted physical T\>0, no thermodynamic zero-temperature inference.

At q=qt, C=(1-qt)cva+qt\*(cpv-Lprime). All water liquid; dry gas remains if qt\<1. General residual specializes to -qt\*T\*Lsecond; boundary is not automatic compatibility.

At qt=1, C=(1-q)cvv+q\*(cpv-Lprime). No dry air. q=1 is an algebraic extension outside the nonzero-gas-volume approximation. General residual still applies.

If cva=cvv=cpv=0, C=-q\*deriv L and energy=-q\*deriv L\*T. No positivity or division by C; general derivative and nullity criterion still apply under regularity.

Under HasDerivAt (deriv L) ddL T and pointwise C(T)=0, HasDerivAt energy (-q\*T\*ddL) T. A zero effective capacity alone does not give a zero derivative; no inversion to obtain temperature evolution.

L(T)=1+T\*T is ContDiff R 2 on all R, hence meets the open-interval regularity contract. Abstract polynomial witness, not calibrated latent heat.

Computes HasDerivAt quadraticLatent (2\*T) T for all real T by scalar product rule; auxiliary audited separately.

Computes HasDerivAt (deriv quadraticLatent) 2 T for all real T, using the proved first derivative; auxiliary audited separately.

No real a,b represent quadraticLatent(T)=a+b\*T for every real T, proved by values 0,1,-1. Non-affine synthetic witness, not a physical law identification.

For 1/2\<T\<3/2, L=1+T^2, qt=1/2,q=1/4,cpa=3,cpv=4,cva=cvv=2: L,cp,C,cpv-Lprime,R all positive, actual residual=-T/2, compatibility fails. Gas capacities are fixed positive constants. No empirical or solver claim.

For L=L0+ell\*T, actual first derivative ell and actual derivative of deriv L equal to zero; all real parameters. Auxiliary for comparing two caloric tests.

For affine L with L0!=0, actual HasDerivAt energy C proves temperature compatibility; reuses CaloricPhase.phase\_residual to prove phase residual L0 and failure of phase compatibility. A passing temperature test alone is insufficient.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaVortex.CaloricPhase
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
EV-OBL004-CAL, S5 test 2 only. Direct source: ev-source-ev004-energy-closure-v1,
2026-12-01, S4 after D7 and S5. Primary: Kelleners CTR 2003, PDF 9-10,
printed 57-58, definition of cv before (5.2), (5.2), (6.4).
Fixed composition and specific volume; constant gaseous heat capacities; L=L(T).
C is the literal coefficient, not defined as the derivative of energy.
Real extensions include zero temperature and boundary fractions. No fluid
existence, velocity, phase kinetics or empirical conclusion follows.
-/
namespace EnincaVortex.CaloricTemperature

open CaloricPhase

noncomputable section

def capacity (cva cvv cpv qt q : ℝ) (L : ℝ → ℝ) (T : ℝ) : ℝ :=
  cvLiteral cva cvv cpv qt (deriv L T) q

def energy (cva cvv cpv qt q : ℝ) (L : ℝ → ℝ) (T : ℝ) : ℝ :=
  capacity cva cvv cpv qt q L T * T

theorem capacity_reduction (cva cvv cpv qt q : ℝ) (L : ℝ → ℝ) (T : ℝ) :
    capacity cva cvv cpv qt q L T =
      (1 - qt) * cva + qt * cvv + q * (cpv - cvv - deriv L T) := by
  exact (literal_reduction 0 cpv cva cvv T qt (deriv L T) q).2.1

theorem capacity_hasDerivAt (cva cvv cpv qt q T ddL : ℝ) (L : ℝ → ℝ)
    (h2 : HasDerivAt (deriv L) ddL T) :
    HasDerivAt (capacity cva cvv cpv qt q L) (-q * ddL) T := by
  have heq : capacity cva cvv cpv qt q L = fun x =>
      (1 - qt) * cva + qt * cvv + q * (cpv - cvv - deriv L x) := by
    funext x
    exact capacity_reduction cva cvv cpv qt q L x
  rw [heq]
  convert ((h2.const_sub (cpv - cvv)).const_mul q).const_add
    ((1 - qt) * cva + qt * cvv) using 1
  ring

theorem energy_hasDerivAt (cva cvv cpv qt q T ddL : ℝ) (L : ℝ → ℝ)
    (h2 : HasDerivAt (deriv L) ddL T) :
    HasDerivAt (energy cva cvv cpv qt q L)
      (capacity cva cvv cpv qt q L T - q * T * ddL) T := by
  unfold energy
  convert (capacity_hasDerivAt cva cvv cpv qt q T ddL L h2).mul
    (hasDerivAt_id T) using 1
  dsimp
  ring

theorem temperature_residual (cva cvv cpv qt q T ddL : ℝ) (L : ℝ → ℝ)
    (h2 : HasDerivAt (deriv L) ddL T) :
    deriv (energy cva cvv cpv qt q L) T - capacity cva cvv cpv qt q L T =
      -q * T * deriv (deriv L) T := by
  rw [(energy_hasDerivAt cva cvv cpv qt q T ddL L h2).deriv, h2.deriv]
  ring

theorem compatibility_iff (cva cvv cpv qt q T ddL : ℝ) (L : ℝ → ℝ)
    (h2 : HasDerivAt (deriv L) ddL T) :
    deriv (energy cva cvv cpv qt q L) T = capacity cva cvv cpv qt q L T ↔
      q = 0 ∨ T = 0 ∨ deriv (deriv L) T = 0 := by
  rw [← sub_eq_zero, temperature_residual cva cvv cpv qt q T ddL L h2]
  simp only [mul_eq_zero, neg_eq_zero, or_assoc]

theorem compatibility_iff_of_pos (cva cvv cpv qt q T ddL : ℝ) (L : ℝ → ℝ)
    (h2 : HasDerivAt (deriv L) ddL T) (hq : 0 < q) (hT : 0 < T) :
    deriv (energy cva cvv cpv qt q L) T = capacity cva cvv cpv qt q L T ↔
      deriv (deriv L) T = 0 := by
  rw [compatibility_iff cva cvv cpv qt q T ddL L h2]
  simp [ne_of_gt hq, ne_of_gt hT]

-- C2 on an open interval provides the actual second derivative used above.
theorem c2_interval_test (cva cvv cpv qt q T a b : ℝ) (L : ℝ → ℝ)
    (hL : ContDiffOn ℝ 2 L (Set.Ioo a b)) (hT : T ∈ Set.Ioo a b) :
    HasDerivAt L (deriv L T) T ∧
    HasDerivAt (energy cva cvv cpv qt q L)
      (capacity cva cvv cpv qt q L T - q * T * deriv (deriv L) T) T ∧
    deriv (energy cva cvv cpv qt q L) T - capacity cva cvv cpv qt q L T =
      -q * T * deriv (deriv L) T := by
  have hd : ContDiffOn ℝ 1 (deriv L) (Set.Ioo a b) :=
    hL.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h2 := ((hd.differentiableOn (by norm_num)).differentiableAt
    (isOpen_Ioo.mem_nhds hT)).hasDerivAt
  refine ⟨((hL.differentiableOn (by norm_num)).differentiableAt
    (isOpen_Ioo.mem_nhds hT)).hasDerivAt, ?_, ?_⟩
  · exact energy_hasDerivAt cva cvv cpv qt q T _ L h2
  · exact temperature_residual cva cvv cpv qt q T _ L h2

theorem c2_interval_compatibility (cva cvv cpv qt q T a b : ℝ) (L : ℝ → ℝ)
    (hL : ContDiffOn ℝ 2 L (Set.Ioo a b)) (hmem : T ∈ Set.Ioo a b)
    (hq : 0 < q) (hT : 0 < T) :
    deriv (energy cva cvv cpv qt q L) T = capacity cva cvv cpv qt q L T ↔
      deriv (deriv L) T = 0 := by
  have hr := (c2_interval_test cva cvv cpv qt q T a b L hL hmem).2.2
  rw [← sub_eq_zero, hr]
  simp [mul_eq_zero, ne_of_gt hq, ne_of_gt hT]

-- q=0 eliminates all L dependence, even without differentiability of L.
theorem zero_liquid_compatibility (cva cvv cpv qt T : ℝ) (L : ℝ → ℝ) :
    HasDerivAt (energy cva cvv cpv qt 0 L)
      (capacity cva cvv cpv qt 0 L T) T := by
  have heq : energy cva cvv cpv qt 0 L =
      fun x => ((1 - qt) * cva + qt * cvv) * x := by
    funext x
    simp [energy, capacity, cvLiteral]
  rw [heq]
  simpa [capacity, cvLiteral] using
    (hasDerivAt_id T).const_mul ((1 - qt) * cva + qt * cvv)

theorem zero_temperature_compatibility (cva cvv cpv qt q ddL : ℝ) (L : ℝ → ℝ)
    (h2 : HasDerivAt (deriv L) ddL 0) :
    HasDerivAt (energy cva cvv cpv qt q L) (capacity cva cvv cpv qt q L 0) 0 := by
  simpa using energy_hasDerivAt cva cvv cpv qt q 0 ddL L h2

-- Boundary fractions do not force the temperature residual to vanish.
theorem all_liquid_capacity (cva cvv cpv qt : ℝ) (L : ℝ → ℝ) (T : ℝ) :
    capacity cva cvv cpv qt qt L T =
      (1 - qt) * cva + qt * (cpv - deriv L T) := by
  simp [capacity, cvLiteral]

theorem all_water_capacity (cva cvv cpv q : ℝ) (L : ℝ → ℝ) (T : ℝ) :
    capacity cva cvv cpv 1 q L T =
      (1 - q) * cvv + q * (cpv - deriv L T) := by
  simp [capacity, cvLiteral]

theorem zero_capacities (qt q : ℝ) (L : ℝ → ℝ) (T : ℝ) :
    capacity 0 0 0 qt q L T = -q * deriv L T ∧
    energy 0 0 0 qt q L T = -q * deriv L T * T := by
  simp [capacity, energy, cvLiteral]

theorem zero_capacity_derivative (cva cvv cpv qt q T ddL : ℝ) (L : ℝ → ℝ)
    (h2 : HasDerivAt (deriv L) ddL T) (hC : capacity cva cvv cpv qt q L T = 0) :
    HasDerivAt (energy cva cvv cpv qt q L) (-q * T * ddL) T := by
  simpa [hC] using energy_hasDerivAt cva cvv cpv qt q T ddL L h2

def quadraticLatent (T : ℝ) : ℝ := 1 + T * T

theorem quadratic_smooth : ContDiff ℝ 2 quadraticLatent := by
  exact contDiff_const.add (contDiff_id.mul contDiff_id)

theorem quadratic_deriv (T : ℝ) :
    HasDerivAt quadraticLatent (2 * T) T := by
  convert ((hasDerivAt_id T).mul (hasDerivAt_id T)).const_add 1 using 1
  dsimp
  ring

theorem quadratic_second (T : ℝ) : HasDerivAt (deriv quadraticLatent) 2 T := by
  have heq : deriv quadraticLatent = fun x => 2 * x := by
    funext x
    exact (quadratic_deriv x).deriv
  rw [heq]
  simpa using (hasDerivAt_id T).const_mul 2

theorem quadratic_nonaffine :
    ¬ ∃ a b : ℝ, ∀ T : ℝ, quadraticLatent T = a + b * T := by
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  norm_num [quadraticLatent] at h0 h1 hm
  linarith

-- Positive on an open interval; abstract units, not a fit to water properties.
theorem quadratic_positive_witness (T : ℝ) (hlo : 1 / 2 < T) (hhi : T < 3 / 2) :
    0 < quadraticLatent T ∧
    0 < cpLiteral 3 4 (1 / 2) (deriv quadraticLatent T) (1 / 4) ∧
    0 < capacity 2 2 4 (1 / 2) (1 / 4) quadraticLatent T ∧
    0 < 4 - deriv quadraticLatent T ∧
    0 < gasConstant 3 4 2 2 (1 / 2) (deriv quadraticLatent T) (1 / 4) ∧
    deriv (energy 2 2 4 (1 / 2) (1 / 4) quadraticLatent) T -
      capacity 2 2 4 (1 / 2) (1 / 4) quadraticLatent T = -T / 2 ∧
    deriv (energy 2 2 4 (1 / 2) (1 / 4) quadraticLatent) T ≠
      capacity 2 2 4 (1 / 2) (1 / 4) quadraticLatent T := by
  have hd := (quadratic_deriv T).deriv
  have hr := temperature_residual 2 2 4 (1 / 2) (1 / 4) T 2
    quadraticLatent (quadratic_second T)
  rw [(quadratic_second T).deriv] at hr
  have hr' : deriv (energy 2 2 4 (1 / 2) (1 / 4) quadraticLatent) T -
      capacity 2 2 4 (1 / 2) (1 / 4) quadraticLatent T = -T / 2 := by
    linarith [hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, hr', ?_⟩
  · unfold quadraticLatent
    nlinarith [sq_nonneg T]
  · rw [hd]; unfold cpLiteral; linarith
  · unfold capacity cvLiteral; rw [hd]; linarith
  · rw [hd]; linarith
  · rw [hd]; unfold gasConstant cpLiteral cvLiteral; linarith
  · intro heq
    rw [heq, sub_self] at hr'
    linarith

theorem affine_derivatives (L0 ell T : ℝ) :
    HasDerivAt (fun x : ℝ => L0 + ell * x) ell T ∧
    HasDerivAt (deriv (fun x : ℝ => L0 + ell * x)) 0 T := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => L0 + ell * x) ell x := by
    simpa using ((hasDerivAt_id x).const_mul ell).const_add L0
  refine ⟨hd T, ?_⟩
  have heq : deriv (fun x : ℝ => L0 + ell * x) = fun _ => ell := by
    funext x
    exact (hd x).deriv
  rw [heq]
  exact hasDerivAt_const T ell

-- Any affine law passes test 2; a nonzero intercept fails test 1.
theorem affine_test_separation (cpa cpv cva cvv qt q T L0 ell : ℝ) (h0 : L0 ≠ 0) :
    HasDerivAt (energy cva cvv cpv qt q (fun x => L0 + ell * x))
      (capacity cva cvv cpv qt q (fun x => L0 + ell * x) T) T ∧
    deriv (hLiteral cpa cpv cva cvv T qt ell) q + (L0 + ell * T) = L0 ∧
    deriv (hLiteral cpa cpv cva cvv T qt ell) q ≠ -(L0 + ell * T) := by
  obtain ⟨hd, hdd⟩ := affine_derivatives L0 ell T
  have hr := phase_residual cpa cpv cva cvv T qt ell q (fun x => L0 + ell * x) hd
  rw [hd.deriv] at hr
  have hr' : deriv (hLiteral cpa cpv cva cvv T qt ell) q + (L0 + ell * T) = L0 := by
    linarith [hr]
  refine ⟨?_, hr', ?_⟩
  · simpa using energy_hasDerivAt cva cvv cpv qt q T 0 (fun x => L0 + ell * x) hdd
  · intro heq
    apply h0
    linarith [hr']

end
end EnincaVortex.CaloricTemperature
````
