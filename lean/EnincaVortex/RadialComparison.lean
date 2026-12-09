import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
EV-003 candidate, EV-L001–019. No physical condensation law is assumed or proved.
source_id: ev-source-radial-contract-v2; corpus_id: ev-radial-contract-v2.
Version v2; locators S1–S5 in corpus/enincavortex/ev003-radial-contract-v2.md.
EV-L001–007 retain the statements of the documentary v1 candidate at base
5f8bd37b748eb0ff0319288392b2b67eb71f8812; original file remains unchanged.
RADIAL-COMPARISON.md specifies the transcription and excluded degeneracies.
This candidate is outside the admitted library until fresh compilation,
axiom inspection and two independent scientific reviews are complete.
-/
namespace EnincaVortex

theorem radial_square (r rho g v : ℝ) (hrho : 0 < rho)
    (balance : r * g = rho * v ^ 2) : v ^ 2 = r * g / rho := by
  apply (eq_div_iff (ne_of_gt hrho)).2
  nlinarith [balance]

theorem radial_velocity_ratio (r rs rh gs gh vs vh : ℝ)
    (hr : 0 < r) (hrs : 0 < rs) (hrh : 0 < rh) (hgs : 0 < gs)
    (hs : r * gs = rs * vs ^ 2) (hh : r * gh = rh * vh ^ 2) :
    |vh| / |vs| = Real.sqrt ((rs / rh) * (gh / gs)) := by
  have hsquare := radial_square r rs gs vs hrs hs
  have hhquare := radial_square r rh gh vh hrh hh
  have hratio : (|vh| / |vs|) ^ 2 = (rs / rh) * (gh / gs) := by
    rw [div_pow, sq_abs, sq_abs, hsquare, hhquare]
    field_simp [ne_of_gt hr, ne_of_gt hrs, ne_of_gt hrh, ne_of_gt hgs]
    ring
  rw [← hratio, Real.sqrt_sq_eq_abs]
  exact (abs_of_nonneg (div_nonneg (abs_nonneg vh) (abs_nonneg vs))).symm

theorem radial_square_difference (r rs rh gs gh vs vh : ℝ)
    (hrs : 0 < rs) (hrh : 0 < rh) (hgs : 0 < gs)
    (hs : r * gs = rs * vs ^ 2) (hh : r * gh = rh * vh ^ 2) :
    vh ^ 2 - vs ^ 2 = (r * gs / rh) * (gh / gs - rh / rs) := by
  rw [radial_square r rs gs vs hrs hs, radial_square r rh gh vh hrh hh]
  field_simp [ne_of_gt hrs, ne_of_gt hrh, ne_of_gt hgs]
  ring

theorem radial_amplification_iff (r rs rh gs gh vs vh : ℝ)
    (hr : 0 < r) (hrs : 0 < rs) (hrh : 0 < rh) (hgs : 0 < gs)
    (hs : r * gs = rs * vs ^ 2) (hh : r * gh = rh * vh ^ 2) :
    |vs| < |vh| ↔ rh / rs < gh / gs := by
  have hscale : 0 < r * gs / rh := div_pos (mul_pos hr hgs) hrh
  have hdiff := radial_square_difference r rs rh gs gh vs vh hrs hrh hgs hs hh
  rw [← sq_lt_sq, ← sub_pos, hdiff, mul_pos_iff_of_pos_left hscale, sub_pos]

theorem radial_attenuation_iff (r rs rh gs gh vs vh : ℝ)
    (hr : 0 < r) (hrs : 0 < rs) (hrh : 0 < rh) (hgs : 0 < gs)
    (hs : r * gs = rs * vs ^ 2) (hh : r * gh = rh * vh ^ 2) :
    |vh| < |vs| ↔ gh / gs < rh / rs := by
  have hscale : 0 < r * gs / rh := div_pos (mul_pos hr hgs) hrh
  have hdiff := radial_square_difference r rs rh gs gh vs vh hrs hrh hgs hs hh
  rw [← sq_lt_sq, ← sub_neg, hdiff]
  constructor
  · intro h
    exact sub_neg.mp (neg_of_mul_neg_right h hscale.le)
  · intro h
    exact mul_neg_of_pos_of_neg hscale (sub_neg.mpr h)

theorem radial_equality_iff (r rs rh gs gh vs vh : ℝ)
    (hr : 0 < r) (hrs : 0 < rs) (hrh : 0 < rh) (hgs : 0 < gs)
    (hs : r * gs = rs * vs ^ 2) (hh : r * gh = rh * vh ^ 2) :
    |vh| = |vs| ↔ gh / gs = rh / rs := by
  have ha := radial_amplification_iff r rs rh gs gh vs vh hr hrs hrh hgs hs hh
  have ht := radial_attenuation_iff r rs rh gs gh vs vh hr hrs hrh hgs hs hh
  constructor
  · intro heq
    apply le_antisymm
    · exact le_of_not_gt (fun h => (ne_of_lt (ha.mpr h)) heq.symm)
    · exact le_of_not_gt (fun h => (ne_of_lt (ht.mpr h)) heq)
  · intro heq
    apply le_antisymm
    · exact le_of_not_gt (fun h => (ne_of_lt (ha.mp h)) heq.symm)
    · exact le_of_not_gt (fun h => (ne_of_lt (ht.mp h)) heq)

theorem lower_density_can_attenuate :
    (1 : ℝ) * (1 / 8) = (1 / 2) * (1 / 2) ^ 2 ∧
    (1 : ℝ) * 1 = 1 * 1 ^ 2 ∧ (1 / 2 : ℝ) < 1 ∧ |(1 / 2 : ℝ)| < |(1 : ℝ)| := by
  norm_num [abs_div]

-- EV-L008; source v2 S1. Positivity of rs is a consequence, not a minimal premise.
theorem radial_dry_admissibility (r rs gs vs : ℝ)
    (hr : 0 < r) (hgs : 0 < gs) (hs : r * gs = rs * vs ^ 2) :
    0 < rs ∧ vs ≠ 0 := by
  have hp := mul_pos hr hgs
  constructor
  · by_contra hn
    have hnp := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (sq_nonneg vs)
    linarith
  · intro hz
    have heq : r * gs = 0 := by
      calc
        r * gs = rs * vs ^ 2 := hs
        _ = 0 := by rw [hz]; ring
    exact (ne_of_gt hp) heq

-- EV-L009; source v2 S1. The wet gradient may vanish.
theorem radial_humid_gradient_nonneg (r rh gh vh : ℝ)
    (hr : 0 < r) (hrh : 0 < rh) (hh : r * gh = rh * vh ^ 2) :
    0 ≤ gh := by
  have hp : 0 ≤ r * gh := by rw [hh]; exact mul_nonneg hrh.le (sq_nonneg vh)
  exact nonneg_of_mul_nonneg_right hp hr

-- EV-L010; source v2 S3.
theorem radial_humid_zero_iff (r rh gh vh : ℝ)
    (hr : 0 < r) (hrh : 0 < rh) (hh : r * gh = rh * vh ^ 2) :
    gh = 0 ↔ vh = 0 := by
  constructor
  · intro hz
    have hsq : vh ^ 2 = 0 := by
      simpa only [hz, mul_zero, zero_div] using (radial_square r rh gh vh hrh hh)
    nlinarith only [hsq]
  · intro hz
    have hzprod : r * gh = 0 := by simpa [hz] using hh
    exact (mul_eq_zero.mp hzprod).resolve_left (ne_of_gt hr)

-- EV-L011; source v2 S3. No strict positivity of gh is added.
theorem radial_zero_humid_ratio (r rs rh gs gh vs vh : ℝ)
    (hr : 0 < r) (hrs : 0 < rs) (hrh : 0 < rh) (hgs : 0 < gs)
    (hs : r * gs = rs * vs ^ 2) (hh : r * gh = rh * vh ^ 2) (hgh : gh = 0) :
    vh = 0 ∧ |vh| / |vs| = 0 ∧ |vh| < |vs| := by
  have hvh := (radial_humid_zero_iff r rh gh vh hr hrh hh).mp hgh
  have hvs := (radial_dry_admissibility r rs gs vs hr hgs hs).2
  have hratio := radial_velocity_ratio r rs rh gs gh vs vh hr hrs hrh hgs hs hh
  refine ⟨hvh, ?_, ?_⟩
  · simpa [hgh] using hratio
  · simpa [hvh] using (abs_pos.mpr hvs)

-- EV-L012; source v2 S3. Equal modules do not fix orientation.
theorem signed_velocity_counterexample :
    (1 : ℝ) * 1 = 1 * 1 ^ 2 ∧
    (1 : ℝ) * 1 = 1 * (-1) ^ 2 ∧
    (-1 : ℝ) < 1 ∧ |(-1 : ℝ)| = |(1 : ℝ)| ∧ (-1 : ℝ) / 1 < 0 := by
  norm_num

-- EV-L013; source v2 S4a. Totalized division is not an axial fluid model.
theorem axis_counterexample :
    (0 : ℝ) * 1 = 1 * 0 ^ 2 ∧ (0 : ℝ) * 4 = 1 * 0 ^ 2 ∧
    |(0 : ℝ)| / |(0 : ℝ)| ≠ Real.sqrt ((1 / 1) * (4 / 1)) ∧
    ¬ (|(0 : ℝ)| < |(0 : ℝ)| ↔ (1 : ℝ) / 1 < 4 / 1) := by
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
    norm_num
  norm_num [hsqrt]

-- EV-L014; source v2 S4b. gs = 0 makes the dry denominator vanish.
theorem dry_zero_counterexample :
    (1 : ℝ) * 0 = 1 * 0 ^ 2 ∧ (1 : ℝ) * 1 = 1 * 1 ^ 2 ∧
    |(0 : ℝ)| = 0 ∧
    ¬ (|(1 : ℝ)| < |(0 : ℝ)| ↔ (1 : ℝ) / 0 < 1 / 1) ∧
    |(1 : ℝ)| / |(0 : ℝ)| = Real.sqrt ((1 / 1) * (1 / 0)) := by
  norm_num

-- EV-L015; source v2 S4c.
theorem zero_humid_density_counterexample :
    (1 : ℝ) * 1 = 1 * 1 ^ 2 ∧ (1 : ℝ) * 0 = 0 * 2 ^ 2 ∧
    |(2 : ℝ)| / |(1 : ℝ)| ≠ Real.sqrt ((1 / 0) * (0 / 1)) := by
  norm_num

-- EV-L016; source v2 S4d. Negative density is an algebraic witness only.
theorem negative_humid_density_counterexample :
    (1 : ℝ) * 1 = 1 * 1 ^ 2 ∧ (1 : ℝ) * (-4) = (-1) * 2 ^ 2 ∧
    (-4 : ℝ) < 0 ∧
    ¬ (|(1 : ℝ)| < |(2 : ℝ)| ↔ (-1 : ℝ) / 1 < (-4) / 1) := by
  norm_num

-- EV-L017; source v2 S4e. hh remains true; hs is explicitly false.
theorem omitted_dry_balance_counterexample :
    (1 : ℝ) * 1 ≠ 1 * 2 ^ 2 ∧ (1 : ℝ) * 1 = 1 * 1 ^ 2 ∧
    |(1 : ℝ)| / |(2 : ℝ)| ≠ Real.sqrt ((1 / 1) * (1 / 1)) := by
  norm_num

-- EV-L018; source v2 S4f. hs remains true; hh is explicitly false.
theorem omitted_humid_balance_counterexample :
    (1 : ℝ) * 1 = 1 * 1 ^ 2 ∧ (1 : ℝ) * 1 ≠ 1 * 2 ^ 2 ∧
    |(2 : ℝ)| / |(1 : ℝ)| ≠ Real.sqrt ((1 / 1) * (1 / 1)) := by
  norm_num

-- EV-L019; source v2 S4g. Different radii require the additional radius ratio.
theorem different_radii_counterexample :
    (1 : ℝ) * 1 = 1 * 1 ^ 2 ∧ (4 : ℝ) * 1 = 1 * 2 ^ 2 ∧
    (1 : ℝ) ≠ 4 ∧
    ¬ (|(1 : ℝ)| < |(2 : ℝ)| ↔ (1 : ℝ) / 1 < 1 / 1) := by
  norm_num

end EnincaVortex
