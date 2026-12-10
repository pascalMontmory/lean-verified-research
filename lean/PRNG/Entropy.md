# PRNG/Entropy — source et preuves en Markdown

[Source Lean](Entropy.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `8452cd1e71b66e4efce85888621c1d53df828927094a748291670ae2e9e6c957`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.FiniteLaw.entropy_atom_bound`
- `PRNG.FiniteLaw.entropy_le_log_card`
- `PRNG.FiniteLaw.entropy_nonneg`
- `PRNG.FiniteLaw.mass_le_one`
- `PRNG.FiniteLaw.normalized_entropy_bounds`

## Portée enregistrée

Nonnegativity and log-cardinality upper bound for a finite marginal law, and normalized bounds for at least two bins. Not an entropy-rate or independence guarantee.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.FiniteLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
TACM 2.0 T15: entropy of a finite marginal law, with its normalization domain.
Maximal marginal entropy does not assert independence of successive outputs.
-/

open scoped BigOperators

namespace PRNG.FiniteLaw

theorem mass_le_one {α : Type*} [Fintype α] (μ : Law α) (x : α) : μ.mass x ≤ 1 := by
  classical
  calc
    μ.mass x ≤ ∑ y, μ.mass y := Finset.single_le_sum (fun y _ => μ.nonneg y) (Finset.mem_univ x)
    _ = 1 := μ.total

noncomputable def entropy {α : Type*} [Fintype α] (μ : Law α) : ℝ :=
  ∑ x, -(μ.mass x) * Real.log (μ.mass x)

theorem entropy_nonneg {α : Type*} [Fintype α] (μ : Law α) : 0 ≤ entropy μ := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (μ.nonneg x))
    (Real.log_nonpos (μ.nonneg x) (mass_le_one μ x))

theorem entropy_atom_bound (p n : ℝ) (hp : 0 ≤ p) (hn : 0 < n) :
    -p * Real.log p ≤ p * Real.log n + 1/n - p := by
  by_cases hp0 : p = 0
  · subst p
    simp only [neg_zero, zero_mul, add_zero, zero_add, sub_zero]
    positivity
  · have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hn hpp))) hp
    rw [Real.log_inv, Real.log_mul hn.ne' hp0] at h
    have heq : p * ((n*p)⁻¹ - 1) = 1/n-p := by
      field_simp
      ring
    rw [heq] at h
    nlinarith

theorem entropy_le_log_card {n : ℕ} (hn : 0 < n) (μ : Law (Fin n)) :
    entropy μ ≤ Real.log n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => entropy_atom_bound (μ.mass x) n (μ.nonneg x) hnR)
  have heq : (∑ x : Fin n, (μ.mass x * Real.log n + 1/(n:ℝ) - μ.mass x)) =
      Real.log n := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      μ.total, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  exact heq ▸ h

theorem normalized_entropy_bounds {n : ℕ} (hn : 1 < n) (μ : Law (Fin n)) :
    0 ≤ entropy μ / Real.log n ∧ entropy μ / Real.log n ≤ 1 := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos hnR
  exact ⟨div_nonneg (entropy_nonneg μ) hl.le,
    (div_le_one hl).mpr (entropy_le_log_card (lt_trans Nat.zero_lt_one hn) μ)⟩

end PRNG.FiniteLaw
````
