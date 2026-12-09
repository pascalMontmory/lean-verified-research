import PRNG.FiniteKernel
import Mathlib.Data.Fintype.BigOperators

/-! Pushforwards and product laws on explicit finite probability spaces. -/
open scoped BigOperators
namespace PRNG.FiniteLaw

noncomputable def point {α : Type*} [Fintype α] (s : α) : Law α := by
  classical
  exact {
    mass := fun x => if x = s then 1 else 0
    nonneg := fun x => by dsimp; split_ifs <;> norm_num
    total := by simp}

noncomputable def map {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (f : α → β) : Law β := bind μ (fun x => point (f x))

noncomputable def product {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (ν : Law β) : Law (α × β) where
  mass z := μ.mass z.1 * ν.mass z.2
  nonneg z := mul_nonneg (μ.nonneg z.1) (ν.nonneg z.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ν.total, mul_one, μ.total]

theorem expectation_point {α : Type*} [Fintype α] (s : α) (f : α → ℝ) :
    expectation (point s) f = f s := by
  classical
  simp [point, expectation]

theorem expectation_bind {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) (f : β → ℝ) :
    expectation (bind μ K) f = expectation μ (fun x => expectation (K x) f) := by
  unfold expectation bind
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem expectation_map {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (g : α → β) (f : β → ℝ) :
    expectation (map μ g) f = expectation μ (fun x => f (g x)) := by
  rw [map, expectation_bind]
  simp only [expectation_point]

theorem expectation_product {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (ν : Law β) (f : α → ℝ) (g : β → ℝ) :
    expectation (product μ ν) (fun z => f z.1 * g z.2) =
      expectation μ f * expectation ν g := by
  unfold expectation product
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem expectation_sum {α ι : Type*} [Fintype α] [Fintype ι]
    (μ : Law α) (f : ι → α → ℝ) :
    expectation μ (fun x => ∑ i, f i x) = ∑ i, expectation μ (f i) := by
  unfold expectation
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end PRNG.FiniteLaw
