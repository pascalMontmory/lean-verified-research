# PRNG/FiniteLaw — source et preuves en Markdown

[Source Lean](FiniteLaw.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `84b89bdf9d121af932b6b756d176fbd88dd7fa4820c86cae654d6682c1116afb`.
- Déclarations de ce fichier dans le catalogue : **15**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.FiniteLaw.centered_expectation_zero`
- `PRNG.FiniteLaw.expectation_add`
- `PRNG.FiniteLaw.expectation_bounds`
- `PRNG.FiniteLaw.expectation_const`
- `PRNG.FiniteLaw.expectation_difference_centered`
- `PRNG.FiniteLaw.expectation_mono`
- `PRNG.FiniteLaw.expectation_nonneg`
- `PRNG.FiniteLaw.expectation_smul`
- `PRNG.FiniteLaw.expectation_tv_bound`
- `PRNG.FiniteLaw.mse_bias_variance`
- `PRNG.FiniteLaw.tv_le_one`
- `PRNG.FiniteLaw.tv_nonneg`
- `PRNG.FiniteLaw.tv_triangle`
- `PRNG.FiniteLaw.variance_bounded`
- `PRNG.FiniteLaw.variance_nonneg`

## Portée enregistrée

Explicit normalized finite laws, expectation, total variation and its oscillation bound, bias-variance identity and Popoviciu bound. No implicit randomness or independence.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite probability laws for exhaustive seed experiments (TACM 2.0 T1/T7/T9).
Probabilities are part of the model. A fixed deterministic stream does not
acquire independence or a continuous distribution from this formalization.
-/

open scoped BigOperators

namespace PRNG.FiniteLaw

structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

noncomputable def expectation {α : Type*} [Fintype α] (μ : Law α) (f : α → ℝ) : ℝ :=
  ∑ x, μ.mass x * f x

noncomputable def tv {α : Type*} [Fintype α] (μ ν : Law α) : ℝ :=
  (∑ x, |μ.mass x - ν.mass x|) / 2

theorem expectation_const {α : Type*} [Fintype α] (μ : Law α) (c : ℝ) :
    expectation μ (fun _ => c) = c := by
  simp [expectation, ← Finset.sum_mul, μ.total]

theorem expectation_add {α : Type*} [Fintype α] (μ : Law α) (f g : α → ℝ) :
    expectation μ (fun x => f x + g x) = expectation μ f + expectation μ g := by
  simp [expectation, mul_add, Finset.sum_add_distrib]

theorem expectation_smul {α : Type*} [Fintype α] (μ : Law α) (f : α → ℝ) (c : ℝ) :
    expectation μ (fun x => c * f x) = c * expectation μ f := by
  simp [expectation, Finset.mul_sum, mul_left_comm]

theorem expectation_nonneg {α : Type*} [Fintype α] (μ : Law α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ expectation μ f := by
  exact Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (hf x)

theorem expectation_mono {α : Type*} [Fintype α] (μ : Law α) (f g : α → ℝ)
    (hfg : ∀ x, f x ≤ g x) : expectation μ f ≤ expectation μ g := by
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (μ.nonneg x)

theorem expectation_bounds {α : Type*} [Fintype α] (μ : Law α)
    (f : α → ℝ) (a b : ℝ) (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) :
    a ≤ expectation μ f ∧ expectation μ f ≤ b := by
  constructor
  · simpa only [expectation_const] using expectation_mono μ (fun _ => a) f ha
  · simpa only [expectation_const] using expectation_mono μ f (fun _ => b) hb

theorem tv_nonneg {α : Type*} [Fintype α] (μ ν : Law α) : 0 ≤ tv μ ν := by
  exact div_nonneg (Finset.sum_nonneg fun x _ => abs_nonneg _) (by norm_num)

theorem tv_le_one {α : Type*} [Fintype α] (μ ν : Law α) : tv μ ν ≤ 1 := by
  have h : (∑ x, |μ.mass x - ν.mass x|) ≤ 2 := by
    calc
      _ ≤ ∑ x, (μ.mass x + ν.mass x) := by
        apply Finset.sum_le_sum
        intro x _
        exact (abs_le.mpr ⟨by linarith [μ.nonneg x], by linarith [ν.nonneg x]⟩)
      _ = 2 := by rw [Finset.sum_add_distrib, μ.total, ν.total]; norm_num
  unfold tv
  linarith

theorem tv_triangle {α : Type*} [Fintype α] (μ ν ξ : Law α) :
    tv μ ξ ≤ tv μ ν + tv ν ξ := by
  have h : (∑ x, |μ.mass x - ξ.mass x|) ≤
      (∑ x, |μ.mass x - ν.mass x|) + ∑ x, |ν.mass x - ξ.mass x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _
  unfold tv
  linarith

theorem expectation_difference_centered {α : Type*} [Fintype α]
    (μ ν : Law α) (f : α → ℝ) (c : ℝ) :
    expectation μ f - expectation ν f =
      ∑ x, (μ.mass x - ν.mass x) * (f x - c) := by
  have h : (∑ x, (μ.mass x - ν.mass x) * (f x - c)) =
      (∑ x, μ.mass x * f x) - (∑ x, ν.mass x * f x) -
        c * ((∑ x, μ.mass x) - ∑ x, ν.mass x) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h, μ.total, ν.total]
  simp [expectation]

/-- The oscillation bound uses the whole finite law, not a few histogram scores. -/
theorem expectation_tv_bound {α : Type*} [Fintype α]
    (μ ν : Law α) (f : α → ℝ) (a b : ℝ)
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) :
    |expectation μ f - expectation ν f| ≤ (b - a) * tv μ ν := by
  rw [expectation_difference_centered μ ν f ((a+b)/2)]
  calc
    _ ≤ ∑ x, |(μ.mass x - ν.mass x) * (f x - (a+b)/2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |μ.mass x - ν.mass x| * ((b-a)/2) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [ha x], by linarith [hb x]⟩
    _ = _ := by rw [← Finset.sum_mul]; unfold tv; ring

noncomputable def variance {α : Type*} [Fintype α] (μ : Law α) (f : α → ℝ) :=
  expectation μ (fun x => (f x - expectation μ f)^2)

theorem centered_expectation_zero {α : Type*} [Fintype α] (μ : Law α) (f : α → ℝ) :
    expectation μ (fun x => f x - expectation μ f) = 0 := by
  simp [expectation, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.total]

theorem mse_bias_variance {α : Type*} [Fintype α] (μ : Law α) (f : α → ℝ) (target : ℝ) :
    expectation μ (fun x => (f x - target)^2) =
      variance μ f + (expectation μ f - target)^2 := by
  have h : (fun x => (f x - target)^2) = (fun x =>
      (f x - expectation μ f)^2 +
        2 * (expectation μ f - target) * (f x - expectation μ f) +
          (expectation μ f - target)^2) := by
    funext x
    ring
  rw [h, expectation_add, expectation_add, expectation_smul,
    centered_expectation_zero, expectation_const]
  simp [variance]

theorem variance_nonneg {α : Type*} [Fintype α] (μ : Law α) (f : α → ℝ) :
    0 ≤ variance μ f := expectation_nonneg μ _ (fun _ => sq_nonneg _)

/-- Popoviciu's inequality for an explicitly supplied finite probability law. -/
theorem variance_bounded {α : Type*} [Fintype α] (μ : Law α)
    (f : α → ℝ) (a b : ℝ)
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) :
    variance μ f ≤ (b-a)^2 / 4 := by
  have hp : ∀ x, (f x - (a+b)/2)^2 ≤ (b-a)^2/4 := by
    intro x
    nlinarith [mul_nonneg (sub_nonneg.mpr (ha x)) (sub_nonneg.mpr (hb x))]
  have h := expectation_mono μ (fun x => (f x - (a+b)/2)^2)
    (fun _ => (b-a)^2/4) hp
  rw [expectation_const, mse_bias_variance] at h
  nlinarith [sq_nonneg (expectation μ f - (a+b)/2)]

end PRNG.FiniteLaw
````
