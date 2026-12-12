# Transfer/Limits — source et preuves en Markdown

[Source Lean](Limits.lean) · [Formules et portée](../../docs/filtered-twin-primes.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `6e142bf06cc7d4a35319caa0d869c7e740329d566189c454198b47bcfc863fca`.
- Déclarations de ce fichier dans le catalogue : **2**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `TwinTransfer.cutoff_error_bound`
- `TwinTransfer.uniform_cutoff_transfer`

## Portée enregistrée

Uniform cutoff-transfer and truncation-error statements under their explicit approximation and limit hypotheses.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Transfer.Basic
import Mathlib.Analysis.SpecificLimits.Normed

namespace TwinTransfer
open Filter
open scoped Topology BigOperators Classical
noncomputable section

/-- A finite-cutoff limit transfers only with uniform normalized tail control. -/
theorem uniform_cutoff_transfer (f : ℕ → ℝ) (a : ℕ → ℕ → ℝ)
    (c : ℕ → ℝ) (C : ℝ)
    (hfinite : ∀ h, Tendsto (a h) atTop (𝓝 (c h)))
    (hcoeff : Tendsto c atTop (𝓝 C))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ h0 : ℕ, ∀ h ≥ h0,
      ∃ x0 : ℕ, ∀ x ≥ x0, |f x - a h x| ≤ ε) :
    Tendsto f atTop (𝓝 C) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have he : 0 < ε / 3 := by linarith
  obtain ⟨h0, hh0⟩ := htail (ε / 3) he
  obtain ⟨h1, hh1⟩ := Metric.tendsto_atTop.mp hcoeff (ε / 3) he
  let h := max h0 h1
  obtain ⟨x0, hx0⟩ := hh0 h (le_max_left _ _)
  obtain ⟨x1, hx1⟩ := Metric.tendsto_atTop.mp (hfinite h) (ε / 3) he
  refine ⟨max x0 x1, ?_⟩
  intro x hx
  have hA := hx0 x (le_trans (le_max_left _ _) hx)
  have hB := hx1 x (le_trans (le_max_right _ _) hx)
  have hC := hh1 h (le_max_right _ _)
  rw [Real.dist_eq] at hB hC ⊢
  calc
    |f x - C| = |(f x - a h x) + (a h x - c h) + (c h - C)| := by congr 1; ring
    _ ≤ |f x - a h x| + |a h x - c h| + |c h - C| := abs_add_three _ _ _
    _ < ε := by linarith

noncomputable def realCount (S : Finset ℕ) (P : ℕ → Prop) : ℝ :=
  ∑ n ∈ S, if P n then 1 else 0

/-- A cutoff removes only elements of its explicitly stated tail set. -/
theorem cutoff_error_bound (S : Finset ℕ) (full cut tail : ℕ → Prop)
    (hsub : ∀ n ∈ S, cut n → full n)
    (htail : ∀ n ∈ S, full n → ¬ cut n → tail n) :
    0 ≤ realCount S full - realCount S cut ∧
    realCount S full - realCount S cut ≤ realCount S tail := by
  unfold realCount
  rw [← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro n hn
    by_cases hf : full n <;> by_cases hc : cut n
    · simp [hf, hc]
    · simp [hf, hc]
    · exact False.elim (hf (hsub n hn hc))
    · simp [hf, hc]
  · apply Finset.sum_le_sum
    intro n hn
    by_cases hf : full n <;> by_cases hc : cut n
    · simp [hf, hc]; positivity
    · simp [hf, hc, htail n hn hf hc]
    · exact False.elim (hf (hsub n hn hc))
    · simp [hf, hc]; positivity

end
end TwinTransfer
````
