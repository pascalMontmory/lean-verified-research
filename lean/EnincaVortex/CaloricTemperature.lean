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
