import JanusAudit.KineticGaussian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
Source: src-2025-kinetic, corpus doc-d717dd21e86f, ASS 370:121 (2025),
PDF/printed p.2 (5),(7), p.6 (75)-(79), p.7 (80),(88)-(89).
The signed third component below is an explicit reconstruction of the ambiguous
printed (77), not a literal transcription or an author-approved erratum.
Cartesian velocity space is Fin 3 -> R with product Lebesgue measure. No claim
that its default norm, or that of the nested product, is the Euclidean norm.
Position and mean-velocity parameter are fixed throughout velocity integration.
-/

noncomputable section
open MeasureTheory

namespace JanusAudit

/-- Rows are er, ep, er cross ep, for k=(0,0,1). -/
def kineticFrame (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := Real.sqrt (x^2 + y^2 + z^2)
  let r := Real.sqrt (x^2 + y^2)
  !![x/s, y/s, z/s;
     -y/r, x/r, 0;
     -x*z/(s*r), -y*z/(s*r), r/s]

/-- The off-axis condition supplies both nonzero geometric denominators. -/
theorem kinetic_frame_radii (x y z : ℝ) (h : 0 < x^2 + y^2) :
    0 < Real.sqrt (x^2 + y^2) ∧ 0 < Real.sqrt (x^2 + y^2 + z^2) := by
  constructor
  · exact Real.sqrt_pos.2 h
  · apply Real.sqrt_pos.2
    nlinarith [sq_nonneg z]

/-- Determinant one is derived from the explicit coordinates, not assumed. -/
theorem kinetic_frame_det (x y z : ℝ) (h : 0 < x^2 + y^2) :
    (kineticFrame x y z).det = 1 := by
  obtain ⟨hr, hs⟩ := kinetic_frame_radii x y z h
  have hr2 := Real.sq_sqrt (le_of_lt h)
  have hs2 : (Real.sqrt (x^2 + y^2 + z^2))^2 = x^2 + y^2 + z^2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg z])
  simp only [kineticFrame, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, mul_zero, sub_zero, zero_mul, add_zero]
  generalize _hsdef : Real.sqrt (x^2 + y^2 + z^2) = s at *
  generalize _hrdef : Real.sqrt (x^2 + y^2) = r at *
  calc
    _ = (x^2 + y^2) * (r^2 + z^2) / (s^2 * r^2) := by
      field_simp [ne_of_gt hr, ne_of_gt hs]
      ring
    _ = 1 := by
      rw [hr2, hs2]
      have hs0 : x^2 + y^2 + z^2 ≠ 0 := by nlinarith [sq_nonneg z]
      field_simp [ne_of_gt h, hs0]
      ring

/-- A mere reassociation of the three velocity coordinates. -/
def kineticTriple : (Fin 3 → ℝ) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ)))

theorem kinetic_triple_apply (v : Fin 3 → ℝ) :
    kineticTriple v = (v 0, (v 1, v 2)) := by rfl

theorem kinetic_triple_measurePreserving :
    MeasurePreserving kineticTriple volume (volume.prod (volume.prod volume)) := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ)))).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0)

/-- Absolute Cartesian velocity to the reconstructed signed principal components. -/
def kineticCoords (x y z : ℝ) (c v : Fin 3 → ℝ) : ℝ × (ℝ × ℝ) :=
  kineticTriple ((Matrix.toLin' (kineticFrame x y z)) (v - c))

/-- Explicit signed scalar coordinates; coefficients are held fixed in velocity. -/
theorem kinetic_coords_apply (x y z : ℝ) (c v : Fin 3 → ℝ) :
    kineticCoords x y z c v =
      let s := Real.sqrt (x^2 + y^2 + z^2)
      let r := Real.sqrt (x^2 + y^2)
      let u := v - c
      (x/s*u 0 + (y/s*u 1 + z/s*u 2),
        (-y/r*u 0 + x/r*u 1,
          -x*z/(s*r)*u 0 + (-y*z/(s*r)*u 1 + r/s*u 2))) := by
  simp [kineticCoords, kinetic_triple_apply, kineticFrame, Matrix.toLin'_apply,
    Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_succ, add_assoc]
  constructor
  · ring
  · constructor <;> ring

/-- On the excluded axis the totalized formula loses a Cartesian component.
This diagnoses this coordinate formula, not a physical singularity. -/
theorem kinetic_coords_axis_not_injective (z : ℝ) (c : Fin 3 → ℝ) :
    ¬ Function.Injective (kineticCoords 0 0 z c) := by
  intro hi
  have he : kineticCoords 0 0 z c ![1, 0, 0] =
      kineticCoords 0 0 z c ![0, 0, 0] := by
    simp [kinetic_coords_apply]
  have hc := congrFun (hi he) 0
  norm_num at hc

theorem kinetic_coords_measurePreserving (x y z : ℝ) (c : Fin 3 → ℝ)
    (h : 0 < x^2 + y^2) :
    MeasurePreserving (kineticCoords x y z c) volume
      (volume.prod (volume.prod volume)) := by
  have hd := kinetic_frame_det x y z h
  have hm : MeasurePreserving (Matrix.toLin' (kineticFrame x y z)) volume volume := by
    refine ⟨(LinearMap.continuous_on_pi _).measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hd]; norm_num), hd]
    simp
  exact kinetic_triple_measurePreserving.comp
    (hm.comp (measurePreserving_sub_right volume c))

/-- Pullback of the literal (88), with a genuine finite velocity integral. -/
theorem kinetic_cartesian_integrable (x y z t P Q f0 : ℝ) (c : Fin 3 → ℝ)
    (h : 0 < x^2 + y^2) (ht : 0 < t) (hP : 0 < P) (hQ : 0 < Q) :
    Integrable (fun v => kinetic88 t P Q f0 (kineticCoords x y z c v)) volume := by
  have hi := kinetic88_integrable t P Q f0 ht hP hQ
  exact ((kinetic_coords_measurePreserving x y z c h).integrable_comp
    hi.aestronglyMeasurable).2 hi

/-- Transport the existing Gaussian result; normalization is never a premise. -/
theorem kinetic_cartesian_normalized (x y z t P Q n : ℝ) (c : Fin 3 → ℝ)
    (h : 0 < x^2 + y^2) (ht : 0 < t) (hP : 0 < P) (hQ : 0 < Q) :
    (∫ v, kinetic88 t P Q (kinetic89 t P Q n) (kineticCoords x y z c v)) = n := by
  have hm := kinetic_coords_measurePreserving x y z c h
  have hi := kinetic88_integrable t P Q (kinetic89 t P Q n) ht hP hQ
  have he := integral_map hm.measurable.aemeasurable
    (hm.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [hm.map_eq] at he
  exact he.symm.trans (kinetic88_normalized t P Q n ht hP hQ)

end JanusAudit
