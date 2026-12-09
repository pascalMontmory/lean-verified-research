# PRNG/ExpectedShortfall — source et preuves en Markdown

[Source Lean](ExpectedShortfall.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `e3455948ba5c892c3807b4f5a5144d00b017d92340922e46a331f6b61f8d7928`.
- Déclarations de ce fichier dans le catalogue : **11**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `PRNG.ExpectedShortfall.atom_corrected_formula`
- `PRNG.ExpectedShortfall.atom_example_es`
- `PRNG.ExpectedShortfall.atom_example_minimum`
- `PRNG.ExpectedShortfall.atom_example_quantile`
- `PRNG.ExpectedShortfall.conditional_tail_is_different`
- `PRNG.ExpectedShortfall.coupled_es_bound`
- `PRNG.ExpectedShortfall.coupled_objective_bound`
- `PRNG.ExpectedShortfall.hinge_lipschitz`
- `PRNG.ExpectedShortfall.hinge_lower_left`
- `PRNG.ExpectedShortfall.hinge_lower_right`
- `PRNG.ExpectedShortfall.quantile_minimizes`

## Portée enregistrée

Finite-law quantile inequalities imply global minimization of the hinge objective; atom-corrected formula, exact discrete example, Lipschitz hinge and stability under a specified finite coupling. No DKW or CLT.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.FiniteProbability
import Mathlib.Algebra.BigOperators.Fin

/-!
TACM 2.0 T16/T17, finite laws: the quantile minimizes the hinge objective,
including atoms. This does not formalize a central limit theorem or DKW.
-/
open scoped BigOperators
namespace PRNG.ExpectedShortfall
open FiniteLaw FiniteProbability

noncomputable def hinge (x t : ℝ) : ℝ := max (x-t) 0
noncomputable def objective {α : Type*} [Fintype α]
    (μ : Law α) (X : α → ℝ) (p t : ℝ) : ℝ :=
  t + expectation μ (fun x => hinge (X x) t) / (1-p)

theorem hinge_lipschitz (x y t : ℝ) : |hinge x t - hinge y t| ≤ |x-y| := by
  unfold hinge
  rcases le_total x t with hx | hx <;> rcases le_total y t with hy | hy
  · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr hy)]
    simp
  · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hy)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hy)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_left (sub_nonneg.mpr hy)]
    have h : x-t-(y-t) = x-y := by ring
    rw [h]

theorem hinge_lower_right (x q t : ℝ) :
    hinge x q - (t-q)*(if q < x then 1 else 0) ≤ hinge x t := by
  by_cases hx : q < x
  · rw [if_pos hx, mul_one, hinge, max_eq_left (by linarith)]
    have h : x-q-(t-q) = x-t := by ring
    rw [h]
    exact le_max_left _ _
  · rw [if_neg hx, mul_zero, sub_zero, hinge, max_eq_right (by linarith)]
    exact le_max_right _ _

theorem hinge_lower_left (x q t : ℝ) (htq : t ≤ q) :
    hinge x q + (q-t)*(if q ≤ x then 1 else 0) ≤ hinge x t := by
  by_cases hx : q ≤ x
  · rw [if_pos hx, mul_one, hinge, max_eq_left (by linarith),
      hinge, max_eq_left (by linarith)]
    linarith
  · rw [if_neg hx, mul_zero, add_zero, hinge, max_eq_right (by linarith)]
    exact le_max_right _ _

/-- Quantile inequalities allow an atom at q; the minimizer is global. -/
theorem quantile_minimizes {α : Type*} [Fintype α] (μ : Law α) (X : α → ℝ)
    (p q : ℝ) (hp : p < 1)
    (hgt : probability μ (fun x => q < X x) ≤ 1-p)
    (hge : 1-p ≤ probability μ (fun x => q ≤ X x)) (t : ℝ) :
    objective μ X p q ≤ objective μ X p t := by
  classical
  have hd : 0 < 1-p := sub_pos.mpr hp
  unfold objective
  apply (mul_le_mul_right hd).mp
  -- Multiplying both sides by the positive tail probability is exact.
  have he (z : ℝ) :
      (z + expectation μ (fun x => hinge (X x) z)/(1-p))*(1-p) =
        z*(1-p)+expectation μ (fun x => hinge (X x) z) := by field_simp
  rw [he, he]
  rcases le_total q t with hqt | htq
  · have h := expectation_mono μ
      (fun x => hinge (X x) q + (-(t-q))*(if q < X x then 1 else 0))
      (fun x => hinge (X x) t) (fun x => by
        dsimp
        have h := hinge_lower_right (X x) q t
        nlinarith)
    rw [expectation_add, expectation_smul] at h
    change expectation μ (fun x => hinge (X x) q) +
      (-(t-q))* probability μ (fun x => q < X x) ≤ _ at h
    have hm := mul_le_mul_of_nonneg_left hgt (sub_nonneg.mpr hqt)
    nlinarith
  · have h := expectation_mono μ
      (fun x => hinge (X x) q + (q-t)*(if q ≤ X x then 1 else 0))
      (fun x => hinge (X x) t) (fun x => hinge_lower_left (X x) q t htq)
    rw [expectation_add, expectation_smul] at h
    change expectation μ (fun x => hinge (X x) q) +
      (q-t)* probability μ (fun x => q ≤ X x) ≤ _ at h
    have hm := mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr htq)
    nlinarith

theorem atom_corrected_formula {α : Type*} [Fintype α] (μ : Law α)
    (X : α → ℝ) (p q : ℝ) (hp : p ≠ 1) :
    objective μ X p q =
      (expectation μ (fun x => if q < X x then X x else 0) +
        q*(1-probability μ (fun x => q < X x)-p))/(1-p) := by
  classical
  have hh : (fun x => hinge (X x) q) =
      (fun x => (if q < X x then X x else 0) +
        (-q)*(if q < X x then 1 else 0)) := by
    funext x
    by_cases h : q < X x
    · simp [hinge, h, max_eq_left (by linarith : 0 ≤ X x-q)]; ring
    · simp [hinge, h, max_eq_right (by linarith : X x-q ≤ 0)]
  unfold objective
  rw [hh, expectation_add, expectation_smul]
  change q + (_ + (-q)*probability μ (fun x => q < X x))/(1-p) = _
  have hd : 1-p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  field_simp
  ring

noncomputable def atomLaw : Law (Fin 2) where
  mass i := if i.val = 0 then 9/10 else 1/10
  nonneg i := by dsimp; split_ifs <;> norm_num
  total := by norm_num [Fin.sum_univ_succ]

def loss (i : Fin 2) : ℝ := if i.val = 0 then 0 else 10

theorem atom_example_quantile :
    probability atomLaw (fun i => 0 < loss i) ≤ 1-(17/20:ℝ) ∧
    1-(17/20:ℝ) ≤ probability atomLaw (fun i => 0 ≤ loss i) := by
  norm_num [probability, expectation, atomLaw, loss, Fin.sum_univ_succ]

theorem atom_example_es : objective atomLaw loss (17/20) 0 = 20/3 := by
  norm_num [objective, expectation, atomLaw, loss, hinge, Fin.sum_univ_succ]

theorem atom_example_minimum (t : ℝ) : (20/3:ℝ) ≤ objective atomLaw loss (17/20) t := by
  rw [← atom_example_es]
  exact quantile_minimizes atomLaw loss (17/20) 0 (by norm_num)
    atom_example_quantile.1 atom_example_quantile.2 t

theorem conditional_tail_is_different :
    expectation atomLaw (fun i => if 0 < loss i then loss i else 0) /
      probability atomLaw (fun i => 0 < loss i) = 10 ∧ (20/3:ℝ) ≠ 10 := by
  norm_num [expectation, probability, atomLaw, loss, Fin.sum_univ_succ]

/-- Bound for any specified finite coupling X,Y; no independent coupling is required. -/
theorem coupled_objective_bound {α : Type*} [Fintype α] (μ : Law α)
    (X Y : α → ℝ) (p t : ℝ) (hp : p < 1) :
    |objective μ X p t - objective μ Y p t| ≤
      expectation μ (fun x => |X x-Y x|)/(1-p) := by
  have hd : 0 < 1-p := sub_pos.mpr hp
  have he : objective μ X p t-objective μ Y p t =
      (∑ x, μ.mass x*(hinge (X x) t-hinge (Y x) t))/(1-p) := by
    simp only [objective, expectation, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [he, abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  calc
    _ ≤ ∑ x, |μ.mass x*(hinge (X x) t-hinge (Y x) t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ expectation μ (fun x => |X x-Y x|) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, abs_of_nonneg (μ.nonneg x)]
      exact mul_le_mul_of_nonneg_left (hinge_lipschitz (X x) (Y x) t) (μ.nonneg x)

/-- Finite-coupling ES stability, the bound underlying the Wasserstein version. -/
theorem coupled_es_bound {α : Type*} [Fintype α] (μ : Law α)
    (X Y : α → ℝ) (p qX qY : ℝ) (hp : p < 1)
    (hXgt : probability μ (fun x => qX < X x) ≤ 1-p)
    (hXge : 1-p ≤ probability μ (fun x => qX ≤ X x))
    (hYgt : probability μ (fun x => qY < Y x) ≤ 1-p)
    (hYge : 1-p ≤ probability μ (fun x => qY ≤ Y x)) :
    |objective μ X p qX-objective μ Y p qY| ≤
      expectation μ (fun x => |X x-Y x|)/(1-p) := by
  have hx := quantile_minimizes μ X p qX hp hXgt hXge qY
  have hy := quantile_minimizes μ Y p qY hp hYgt hYge qX
  have hbX := abs_le.mp (coupled_objective_bound μ X Y p qX hp)
  have hbY := abs_le.mp (coupled_objective_bound μ X Y p qY hp)
  exact abs_le.mpr ⟨by linarith [hbX.1], by linarith [hbY.2]⟩

end PRNG.ExpectedShortfall
````
