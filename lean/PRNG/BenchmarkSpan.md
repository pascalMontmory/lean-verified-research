# PRNG/BenchmarkSpan — source et preuves en Markdown

[Source Lean](BenchmarkSpan.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `3299407d4fbadab0da36aed1954798f49e0096ad119608acf8e5b7a154d3579c`.
- Déclarations de ce fichier dans le catalogue : **9**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `PRNG.BenchmarkSpan.all_combinations_improve`
- `PRNG.BenchmarkSpan.all_errors_unbiased`
- `PRNG.BenchmarkSpan.both_benchmarks_improve`
- `PRNG.BenchmarkSpan.modified_risk`
- `PRNG.BenchmarkSpan.old_risk`
- `PRNG.BenchmarkSpan.quadratic_certificate`
- `PRNG.BenchmarkSpan.risk_expansion`
- `PRNG.BenchmarkSpan.robust_quadratic_certificate`
- `PRNG.BenchmarkSpan.sum_workload_worsens`

## Portée enregistrée

Exact expansion of MSE for linear combinations of two workload errors; a sufficient 2x2 positive-semidefinite moment certificate and a conservative interval version. Explicit unbiased four-seed errors improve both separate benchmarks but worsen their sum. The criterion requires true moments or valid simultaneous bounds, not uncalibrated sample estimates.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.LagBlindSpot

/-! TACM extension: compare MSE on the linear span of workloads, rather than
only on the diagonal of a benchmark table. Exact finite seed laws include bias.
The 2x2 positive-semidefinite criterion is classical; its use here provides a
checkable workload certificate, not a universal PRNG improvement guarantee. -/
open scoped BigOperators
namespace PRNG.BenchmarkSpan
open FiniteLaw

noncomputable def risk {α : Type*} [Fintype α] (μ : Law α)
    (e₀ e₁ : α → ℝ) (a b : ℝ) := expectation μ (fun s => (a*e₀ s+b*e₁ s)^2)

theorem risk_expansion {α : Type*} [Fintype α] (μ : Law α)
    (e₀ e₁ : α → ℝ) (a b : ℝ) :
    risk μ e₀ e₁ a b = a^2*expectation μ (fun s => (e₀ s)^2) +
      2*a*b*expectation μ (fun s => e₀ s*e₁ s) + b^2*expectation μ (fun s => (e₁ s)^2) := by
  unfold risk expectation
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem quadratic_certificate (A B C x y : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hdet : 0 ≤ A*C-B^2) :
    0 ≤ A*x^2+2*B*x*y+C*y^2 := by
  rcases hA.eq_or_lt with h | h
  · have hB : B = 0 := by rw [← h] at hdet; nlinarith [sq_nonneg B]
    rw [← h,hB]
    simpa using mul_nonneg hC (sq_nonneg y)
  · have he : A*(A*x^2+2*B*x*y+C*y^2) = (A*x+B*y)^2+(A*C-B^2)*y^2 := by ring
    have hp : 0 ≤ A*(A*x^2+2*B*x*y+C*y^2) := by
      rw [he]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg y))
    exact nonneg_of_mul_nonneg_right hp h

/-- Conservative moment bounds suffice; constructing such bounds from samples
requires a separate simultaneous statistical argument. -/
theorem robust_quadratic_certificate (A B C lowerA upperB lowerC x y : ℝ)
    (hA : lowerA ≤ A) (hC : lowerC ≤ C) (hB : |B| ≤ upperB)
    (ha : 0 ≤ lowerA) (hc : 0 ≤ lowerC)
    (hdet : upperB^2 ≤ lowerA*lowerC) :
    0 ≤ A*x^2+2*B*x*y+C*y^2 := by
  have hb : B^2 ≤ upperB^2 := by
    have hb0 := abs_nonneg B
    nlinarith [sq_abs B]
  have hprod : lowerA*lowerC ≤ A*C :=
    mul_le_mul hA hC hc (le_trans ha hA)
  exact quadratic_certificate A B C x y (le_trans ha hA) (le_trans hc hC) (by linarith)

/-- A certificate for every real linear combination of two workload errors. -/
theorem all_combinations_improve {α : Type*} [Fintype α] (μ : Law α)
    (old₀ old₁ new₀ new₁ : α → ℝ) (A B C : ℝ)
    (h00 : expectation μ (fun s => (old₀ s)^2)-expectation μ (fun s => (new₀ s)^2) = A)
    (h01 : expectation μ (fun s => old₀ s*old₁ s)-expectation μ (fun s => new₀ s*new₁ s) = B)
    (h11 : expectation μ (fun s => (old₁ s)^2)-expectation μ (fun s => (new₁ s)^2) = C)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hdet : 0 ≤ A*C-B^2) (a b : ℝ) :
    risk μ new₀ new₁ a b ≤ risk μ old₀ old₁ a b := by
  rw [risk_expansion,risk_expansion]
  have h := quadratic_certificate A B C a b hA hC hdet
  rw [← h00,← h01,← h11] at h
  nlinarith

noncomputable def first (s : Fin 4) := 2*LagBlindSpot.output s 0-1
noncomputable def second (s : Fin 4) := 2*LagBlindSpot.output s 1-1
noncomputable def modified (s : Fin 4) := (3/4:ℝ)*first s

theorem old_risk (a b : ℝ) : risk LagBlindSpot.seedLaw first second a b = a^2+b^2 := by
  norm_num [risk, expectation, LagBlindSpot.seedLaw, first, second,
    LagBlindSpot.output,LagBlindSpot.bit,Fin.sum_univ_succ]
  ring

theorem modified_risk (a b : ℝ) : risk LagBlindSpot.seedLaw modified modified a b = (9/16:ℝ)*(a+b)^2 := by
  norm_num [risk, expectation, LagBlindSpot.seedLaw, modified, first,
    LagBlindSpot.output,LagBlindSpot.bit,Fin.sum_univ_succ]
  ring

theorem both_benchmarks_improve :
    risk LagBlindSpot.seedLaw modified modified 1 0 < risk LagBlindSpot.seedLaw first second 1 0 ∧
    risk LagBlindSpot.seedLaw modified modified 0 1 < risk LagBlindSpot.seedLaw first second 0 1 := by
  rw [modified_risk,old_risk,modified_risk,old_risk]
  norm_num

theorem sum_workload_worsens :
    risk LagBlindSpot.seedLaw first second 1 1 = 2 ∧
    risk LagBlindSpot.seedLaw modified modified 1 1 = 9/4 := by
  rw [old_risk,modified_risk]
  norm_num

theorem all_errors_unbiased : expectation LagBlindSpot.seedLaw first = 0 ∧
    expectation LagBlindSpot.seedLaw second = 0 ∧ expectation LagBlindSpot.seedLaw modified = 0 := by
  norm_num [expectation,LagBlindSpot.seedLaw,first,second,modified,
    LagBlindSpot.output,LagBlindSpot.bit,Fin.sum_univ_succ]

end PRNG.BenchmarkSpan
````
