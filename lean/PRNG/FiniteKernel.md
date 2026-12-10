# PRNG/FiniteKernel — source et preuves en Markdown

[Source Lean](FiniteKernel.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `6da49fb65ed4543520e731427c39fd81be7b4cd6bb5d27c610c0eb9057128829`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.FiniteLaw.hybrid_error_sum`
- `PRNG.FiniteLaw.hybrid_observable_bound`
- `PRNG.FiniteLaw.kernel_l1_contraction`
- `PRNG.FiniteLaw.tv_bind_kernel_change`
- `PRNG.FiniteLaw.tv_bind_nonexpansive`

## Portée enregistrée

Finite stochastic-kernel contraction, perturbation and hybrid-sum bounds. Construction of full path conditionals from an arbitrary block law remains outside this module.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.FiniteLaw

/-!
Stochastic kernels on finite laws: exact contraction and perturbation bounds.
TACM 2.0 T7. Applying these results to a PRNG requires an actual finite law
and actual conditional kernels; an empirical lag-one matrix does not supply them.
-/

open scoped BigOperators

namespace PRNG.FiniteLaw

noncomputable def bind {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K : α → Law β) : Law β where
  mass y := ∑ x, μ.mass x * (K x).mass y
  nonneg y := Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) ((K x).nonneg y)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (K _).total, mul_one, μ.total]

theorem kernel_l1_contraction {α β : Type*} [Fintype α] [Fintype β]
    (d : α → ℝ) (K : α → Law β) :
    (∑ y, |∑ x, d x * (K x).mass y|) ≤ ∑ x, |d x| := by
  calc
    _ ≤ ∑ y, ∑ x, |d x * (K x).mass y| := by
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |d x| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp [abs_mul, abs_of_nonneg ((K x).nonneg _), ← Finset.mul_sum, (K x).total]

theorem tv_bind_nonexpansive {α β : Type*} [Fintype α] [Fintype β]
    (μ ν : Law α) (K : α → Law β) : tv (bind μ K) (bind ν K) ≤ tv μ ν := by
  have h := kernel_l1_contraction (fun x => μ.mass x - ν.mass x) K
  simp only [sub_mul, Finset.sum_sub_distrib] at h
  change (∑ y, |(∑ x, μ.mass x * (K x).mass y) -
    ∑ x, ν.mass x * (K x).mass y|) / 2 ≤ _
  unfold tv
  linarith

theorem tv_bind_kernel_change {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (K L : α → Law β) :
    tv (bind μ K) (bind μ L) ≤ expectation μ (fun x => tv (K x) (L x)) := by
  have h : (∑ y, |(∑ x, μ.mass x * (K x).mass y) -
      ∑ x, μ.mass x * (L x).mass y|) ≤
        ∑ x, μ.mass x * ∑ y, |(K x).mass y - (L x).mass y| := by
    calc
      _ = ∑ y, |∑ x, μ.mass x * ((K x).mass y - (L x).mass y)| := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ y, ∑ x, |μ.mass x * ((K x).mass y - (L x).mass y)| := by
        exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        simp only [abs_mul, abs_of_nonneg (μ.nonneg x), Finset.mul_sum]
  change (∑ y, |(∑ x, μ.mass x * (K x).mass y) -
      ∑ x, μ.mass x * (L x).mass y|) / 2 ≤ _
  unfold expectation tv
  simp only [← mul_div_assoc, ← Finset.sum_div]
  linarith

theorem hybrid_error_sum {α : Type*} [Fintype α]
    (μ : ℕ → Law α) (δ : ℕ → ℝ) (hstep : ∀ t, tv (μ t) (μ (t+1)) ≤ δ t) (n : ℕ) :
    tv (μ 0) (μ n) ≤ ∑ t ∈ Finset.range n, δ t := by
  induction n with
  | zero => simp [tv]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (tv_triangle (μ 0) (μ n) (μ (n+1))).trans (add_le_add ih (hstep n))

theorem hybrid_observable_bound {α : Type*} [Fintype α]
    (μ : ℕ → Law α) (δ : ℕ → ℝ) (hstep : ∀ t, tv (μ t) (μ (t+1)) ≤ δ t)
    (f : α → ℝ) (a b : ℝ) (hab : a ≤ b)
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) (n : ℕ) :
    |expectation (μ 0) f - expectation (μ n) f| ≤
      (b-a) * min 1 (∑ t ∈ Finset.range n, δ t) := by
  apply (expectation_tv_bound (μ 0) (μ n) f a b ha hb).trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab)
  exact le_min (tv_le_one _ _) (hybrid_error_sum μ δ hstep n)

end PRNG.FiniteLaw
````
