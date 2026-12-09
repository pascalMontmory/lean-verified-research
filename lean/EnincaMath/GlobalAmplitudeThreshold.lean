import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
/-!
EM-003, G2 only: strict terminal amplitude for an anchored real defect.
Primary source: docs/programs/enincamath/EM-003-global-amplitude-threshold-v1.md,
v1, lines 65-94, base 850c8890c9246931fa575f1ba1d2922b9673f7d2.
Proof supplied by mathematicien-support, cycle 20261127T195742223333Z.
Names and proof bodies are retained; the #print axioms commands are in Audit.lean.
Integration and fresh final reviews are pending. No physical hypotheses.
-/
open Set Filter
open scoped Topology
namespace EnincaMath

theorem g2_support_left_derivative
    (D : ℝ → ℝ) (h η d : ℝ) (hh : 0 < h)
    (h0 : D 0 = 0)
    (hLip : ∀ x ∈ Icc 0 h, ∀ y ∈ Icc 0 h,
      |D x - D y| ≤ η * |x - y|)
    (hd : HasDerivAt D d h) (hsat : D h = η * h) :
    d = η := by
  have hH : h ∈ Icc 0 h := ⟨hh.le, le_rfl⟩
  have hZ : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  have hlin : ∀ t ∈ Icc 0 h, D t = η * t := by
    intro t ht
    have hb0 := hLip t ht 0 hZ
    simp only [h0, sub_zero, abs_of_nonneg ht.1] at hb0
    have hbH := hLip h hH t ht
    rw [hsat, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hbH
    have hu := (le_abs_self (D t)).trans hb0
    have hl := (le_abs_self (η * h - D t)).trans hbH
    nlinarith
  have ha : HasDerivAt (fun t : ℝ => η * t) η h := by
    simpa using (hasDerivAt_id h).const_mul η
  have hw : HasDerivWithinAt D η (Icc 0 h) h :=
    ha.hasDerivWithinAt.congr_of_mem hlin hH
  exact (uniqueDiffOn_Icc hh h hH).eq_deriv _ hd.hasDerivWithinAt hw

theorem g2_support_positive_impossible
    (D : ℝ → ℝ) (h η d : ℝ) (hh : 0 < h) (hη : 0 < η)
    (h0 : D 0 = 0)
    (hLip : ∀ x ∈ Icc 0 h, ∀ y ∈ Icc 0 h,
      |D x - D y| ≤ η * |x - y|)
    (hd : HasDerivAt D d h)
    (hamp : ∀ᶠ t in 𝓝 h, |D t| ≤ η * h)
    (hsat : D h = η * h) : False := by
  have hdη := g2_support_left_derivative D h η d hh h0 hLip hd hsat
  have hm : IsLocalMax D h := by
    filter_upwards [hamp] with t ht
    calc
      D t ≤ |D t| := le_abs_self _
      _ ≤ η * h := ht
      _ = D h := hsat.symm
  have hd0 := hm.hasDerivAt_eq_zero hd
  linarith

theorem g2_support_strict_terminal
    (D : ℝ → ℝ) (h η d : ℝ) (hh : 0 < h) (hη : 0 < η)
    (h0 : D 0 = 0)
    (hLip : ∀ x ∈ Icc 0 h, ∀ y ∈ Icc 0 h,
      |D x - D y| ≤ η * |x - y|)
    (hd : HasDerivAt D d h)
    (hamp : ∀ᶠ t in 𝓝 h, |D t| ≤ η * h) :
    |D h| < η * h := by
  have hb := hLip h ⟨hh.le, le_rfl⟩ 0 ⟨le_rfl, hh.le⟩
  simp only [h0, sub_zero, abs_of_pos hh] at hb
  by_contra hn
  have heq : |D h| = η * h := le_antisymm hb (le_of_not_gt hn)
  by_cases hs : 0 ≤ D h
  · rw [abs_of_nonneg hs] at heq
    exact g2_support_positive_impossible D h η d hh hη h0 hLip hd hamp heq
  · have hnLip : ∀ x ∈ Icc 0 h, ∀ y ∈ Icc 0 h,
        |(-D x) - (-D y)| ≤ η * |x - y| := by
      intro x hx y hy
      simpa only [neg_sub_neg, abs_sub_comm] using hLip x hx y hy
    have hnamp : ∀ᶠ t in 𝓝 h, |(-D t)| ≤ η * h := by
      simpa only [abs_neg] using hamp
    have hn0 : -D 0 = 0 := by rw [h0, neg_zero]
    rw [abs_of_neg (lt_of_not_ge hs)] at heq
    exact g2_support_positive_impossible (fun t => -D t) h η (-d)
      hh hη hn0 hnLip hd.neg hnamp heq

end EnincaMath
