import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
EV-E011, EV-OBL004-CAL phase test only. Source: ev-source-ev004-energy-closure-v1,
S4 D6-D7 and constant-L witness. Primary: Kelleners 2003, NTRS 20040027990,
PDF 9-10 / printed 57-58, unnumbered mixture enthalpy, (5.1),(5.2),(6.3),(6.4).
The single dL in both capacities is the additional temperature-only L contract,
not an identification of the printed fixed-p and fixed-v derivatives in general.
No energy evolution, solver implementation, velocity or empirical claim.
-/
namespace EnincaVortex.CaloricPhase

noncomputable section

def cpLiteral (cpa cpv qt dL q : ℝ) : ℝ :=
  (1 - qt) * cpa + (qt - q) * cpv + q * (cpv - dL)

def cvLiteral (cva cvv cpv qt dL q : ℝ) : ℝ :=
  (1 - qt) * cva + (qt - q) * cvv + q * (cpv - dL)

def gasConstant (cpa cpv cva cvv qt dL q : ℝ) : ℝ :=
  cpLiteral cpa cpv qt dL q - cvLiteral cva cvv cpv qt dL q

def hLiteral (cpa cpv cva cvv T qt dL q : ℝ) : ℝ :=
  cvLiteral cva cvv cpv qt dL q * T + gasConstant cpa cpv cva cvv qt dL q * T

-- ba and bv are fixed phase references; hl=hv-L, at the same temperature.
def hMixture (cpa cpv ba bv T qt L q : ℝ) : ℝ :=
  (1 - qt) * (cpa * T + ba) + (qt - q) * (cpv * T + bv) +
    q * (cpv * T + bv - L)

theorem literal_reduction (cpa cpv cva cvv T qt dL q : ℝ) :
    cpLiteral cpa cpv qt dL q = (1 - qt) * cpa + qt * cpv - q * dL ∧
    cvLiteral cva cvv cpv qt dL q =
      (1 - qt) * cva + qt * cvv + q * (cpv - cvv - dL) ∧
    gasConstant cpa cpv cva cvv qt dL q =
      (1 - qt) * (cpa - cva) + (qt - q) * (cpv - cvv) ∧
    hLiteral cpa cpv cva cvv T qt dL q =
      ((1 - qt) * cpa + qt * cpv - q * dL) * T := by
  unfold hLiteral gasConstant cpLiteral cvLiteral
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

-- Uses p=rho*R*T and e=cv*T; the passage from p/rho requires rho nonzero.
theorem enthalpy_from_state (cpa cpv cva cvv rho T qt dL q : ℝ) (hr : rho ≠ 0) :
    cvLiteral cva cvv cpv qt dL q * T +
      (rho * gasConstant cpa cpv cva cvv qt dL q * T) / rho =
        hLiteral cpa cpv cva cvv T qt dL q := by
  unfold hLiteral
  field_simp
  ring

theorem phase_hasDerivAt (cpa cpv cva cvv T qt dL q : ℝ) :
    HasDerivAt (hLiteral cpa cpv cva cvv T qt dL) (-T * dL) q := by
  have heq : hLiteral cpa cpv cva cvv T qt dL =
      fun x => ((1 - qt) * cpa + qt * cpv - x * dL) * T := by
    funext x
    exact (literal_reduction cpa cpv cva cvv T qt dL x).2.2.2
  rw [heq]
  convert (((hasDerivAt_id q).mul_const dL).const_sub
    ((1 - qt) * cpa + qt * cpv)).mul_const T using 1
  ring

-- HasDerivAt L dL T identifies the coefficient with a genuine derivative.
theorem phase_residual (cpa cpv cva cvv T qt dL q : ℝ) (L : ℝ → ℝ)
    (hL : HasDerivAt L dL T) :
    deriv (hLiteral cpa cpv cva cvv T qt dL) q + L T = L T - T * deriv L T := by
  rw [(phase_hasDerivAt cpa cpv cva cvv T qt dL q).deriv, hL.deriv]
  ring

theorem phase_compatibility_iff (cpa cpv cva cvv T qt dL q : ℝ) (L : ℝ → ℝ)
    (hL : HasDerivAt L dL T) :
    deriv (hLiteral cpa cpv cva cvv T qt dL) q = -L T ↔ L T = T * deriv L T := by
  rw [(phase_hasDerivAt cpa cpv cva cvv T qt dL q).deriv, hL.deriv]
  constructor <;> intro h <;> linarith

theorem mixture_hasDerivAt (cpa cpv ba bv T qt L q : ℝ) :
    HasDerivAt (hMixture cpa cpv ba bv T qt L) (-L) q := by
  have heq : hMixture cpa cpv ba bv T qt L =
      fun x => (1 - qt) * (cpa * T + ba) + qt * (cpv * T + bv) - x * L := by
    funext x
    unfold hMixture
    ring
  rw [heq]
  convert ((hasDerivAt_id q).mul_const L).const_sub
    ((1 - qt) * (cpa * T + ba) + qt * (cpv * T + bv)) using 1
  ring

theorem reference_gap (cpa cpv cva cvv ba bv T qt dL L q : ℝ) :
    hLiteral cpa cpv cva cvv T qt dL q - hMixture cpa cpv ba bv T qt L q =
      q * (L - T * dL) - ((1 - qt) * ba + qt * bv) := by
  unfold hLiteral gasConstant cpLiteral cvLiteral hMixture
  ring

-- Signed increments: evaporation and the zero increment are included algebraically.
theorem gap_increment (cpa cpv cva cvv ba bv T qt dL L q delta : ℝ) :
    (hLiteral cpa cpv cva cvv T qt dL (q + delta) -
      hLiteral cpa cpv cva cvv T qt dL q) -
    (hMixture cpa cpv ba bv T qt L (q + delta) - hMixture cpa cpv ba bv T qt L q) =
      delta * (L - T * dL) := by
  unfold hLiteral gasConstant cpLiteral cvLiteral hMixture
  ring

theorem two_state_reference_obstruction
    (cpa cpv cva cvv ba bv T qt dL L q1 q2 : ℝ)
    (hq : q1 ≠ q2) (hres : L - T * dL ≠ 0) :
    ¬ (hLiteral cpa cpv cva cvv T qt dL q1 = hMixture cpa cpv ba bv T qt L q1 ∧
       hLiteral cpa cpv cva cvv T qt dL q2 = hMixture cpa cpv ba bv T qt L q2) := by
  rintro ⟨h1, h2⟩
  have hg1 := reference_gap cpa cpv cva cvv ba bv T qt dL L q1
  have hg2 := reference_gap cpa cpv cva cvv ba bv T qt dL L q2
  rw [h1, sub_self] at hg1
  rw [h2, sub_self] at hg2
  have hz : (q1 - q2) * (L - T * dL) = 0 := by nlinarith [hg1, hg2]
  exact (mul_ne_zero (sub_ne_zero.mpr hq) hres) hz

-- A positive admissible family, not calibrated properties of water.
theorem constant_capacities_positive (ca c Ra Rv qt q : ℝ)
    (ha : Ra < ca) (hv : Rv < c) (hRa : 0 < Ra) (hRv : 0 < Rv)
    (hq : 0 ≤ q) (hqt : q ≤ qt) (ht : qt < 1) :
    0 < cpLiteral ca c qt 0 q ∧
    0 < cvLiteral (ca - Ra) (c - Rv) c qt 0 q ∧
    0 < gasConstant ca c (ca - Ra) (c - Rv) qt 0 q := by
  have hca : 0 < ca := lt_trans hRa ha
  have hc : 0 < c := lt_trans hRv hv
  have hta : 0 < 1 - qt := sub_pos.mpr ht
  have htv : 0 ≤ qt - q := sub_nonneg.mpr hqt
  have hp := mul_pos hta hca
  have hpv := mul_nonneg htv (le_of_lt hc)
  have hpl := mul_nonneg hq (le_of_lt hc)
  have he := mul_pos hta (sub_pos.mpr ha)
  have hev := mul_nonneg htv (le_of_lt (sub_pos.mpr hv))
  have hr := mul_pos hta hRa
  have hrv := mul_nonneg htv (le_of_lt hRv)
  constructor
  · unfold cpLiteral
    simp only [sub_zero]
    linarith only [hp, hpv, hpl]
  constructor
  · unfold cvLiteral
    simp only [sub_zero]
    linarith
  · rw [(literal_reduction ca c (ca - Ra) (c - Rv) 0 qt 0 q).2.2.1]
    have hcaR : ca - (ca - Ra) = Ra := by ring
    have hcR : c - (c - Rv) = Rv := by ring
    rw [hcaR, hcR]
    linarith

theorem constant_positive_witness (ca c Ra Rv L0 rho T qt q : ℝ)
    (ha : Ra < ca) (hv : Rv < c) (hRa : 0 < Ra) (hRv : 0 < Rv)
    (hL : 0 < L0) (hrho : 0 < rho) (hT : 0 < T)
    (hq : 0 ≤ q) (hqt : q ≤ qt) (ht : qt < 1) :
    HasDerivAt (fun _ : ℝ => L0) 0 T ∧
    0 < cpLiteral ca c qt 0 q ∧
    0 < cvLiteral (ca - Ra) (c - Rv) c qt 0 q ∧
    0 < rho * gasConstant ca c (ca - Ra) (c - Rv) qt 0 q * T ∧
    deriv (hLiteral ca c (ca - Ra) (c - Rv) T qt 0) q = 0 ∧
    deriv (hMixture ca c 0 0 T qt L0) q = -L0 ∧
    deriv (hLiteral ca c (ca - Ra) (c - Rv) T qt 0) q + L0 = L0 ∧
    deriv (hLiteral ca c (ca - Ra) (c - Rv) T qt 0) q ≠
      deriv (hMixture ca c 0 0 T qt L0) q := by
  obtain ⟨hp, he, hR⟩ := constant_capacities_positive ca c Ra Rv qt q
    ha hv hRa hRv hq hqt ht
  have hlit := (phase_hasDerivAt ca c (ca - Ra) (c - Rv) T qt 0 q).deriv
  have hmix := (mixture_hasDerivAt ca c 0 0 T qt L0 q).deriv
  simp only [mul_zero] at hlit
  refine ⟨hasDerivAt_const T L0, hp, he, mul_pos (mul_pos hrho hR) hT,
    hlit, hmix, ?_, ?_⟩
  · rw [hlit, zero_add]
  · rw [hlit, hmix]
    linarith

-- Degenerate temperature is algebraically regular, but outside physical T>0.
theorem zero_temperature_residual (cpa cpv cva cvv qt dL q L : ℝ) :
    deriv (hLiteral cpa cpv cva cvv 0 qt dL) q + L = L := by
  rw [(phase_hasDerivAt cpa cpv cva cvv 0 qt dL q).deriv]
  ring

-- Nonvacuous interior instance: abstract units, not an empirical calibration.
theorem constant_interior_witness :
    ∃ qt q : ℝ, 0 < q ∧ q < qt ∧ qt < 1 ∧
      0 < cpLiteral 2 2 qt 0 q ∧ 0 < cvLiteral 1 1 2 qt 0 q ∧
      0 < gasConstant 2 2 1 1 qt 0 q ∧
      deriv (hLiteral 2 2 1 1 1 qt 0) q = 0 ∧
      deriv (hMixture 2 2 0 0 1 qt 1) q = -1 := by
  refine ⟨1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [cpLiteral]
  · norm_num [cvLiteral]
  · norm_num [gasConstant, cpLiteral, cvLiteral]
  · simpa using (phase_hasDerivAt 2 2 1 1 1 (1 / 2) 0 (1 / 4)).deriv
  · exact (mixture_hasDerivAt 2 2 0 0 1 (1 / 2) 1 (1 / 4)).deriv

end
end EnincaVortex.CaloricPhase
