# PRNG/TimeBudget — source et preuves en Markdown

[Source Lean](TimeBudget.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `259e383107644f8cb9af66232ab9fb7d29954985da7c9882a5d7a544b836d260`.
- Déclarations de ce fichier dans le catalogue : **2**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `PRNG.TimeBudget.finite_budget_bound`
- `PRNG.TimeBudget.telescoping_budget`

## Portée enregistrée

Exact telescoping sum and finite upper bound for alpha/\[t(t+1)\] error budgets. Pointwise concentration and infinite-time probability arguments are not derived.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.FiniteProbability

/-! TACM 2.0 T14: exact finite error-budget summation. The pointwise
probability bounds remain explicit inputs; Hoeffding is not derived here. -/
open scoped BigOperators
namespace PRNG.TimeBudget
open FiniteLaw FiniteProbability

theorem telescoping_budget (n : ℕ) :
    (∑ k ∈ Finset.range n, 1/(((k:ℝ)+1)*(k+2))) = 1-1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

theorem finite_budget_bound (n : ℕ) (αlevel : ℝ) (hα : 0 ≤ αlevel) :
    (∑ k ∈ Finset.range n, αlevel/(((k:ℝ)+1)*(k+2))) ≤ αlevel := by
  have he : (∑ k ∈ Finset.range n, αlevel/(((k:ℝ)+1)*(k+2))) =
      αlevel*(1-1/((n:ℝ)+1)) := by
    rw [← telescoping_budget, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  have hp : (0:ℝ) ≤ 1/((n:ℝ)+1) := by positivity
  nlinarith [mul_nonneg hα hp]

end PRNG.TimeBudget
````
