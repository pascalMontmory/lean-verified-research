# CollatzMontmory/FilteredNormalization — source et preuves en Markdown

[Source Lean](FilteredNormalization.lean) · [Formules et portée](../../docs/collatz-montmory.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `6cf35cee1736f86c3ab7e7727424566c542d5d810d16f8293ca58eb9c916154e`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `CollatzMontmory.conditional_normalized_limit`
- `CollatzMontmory.filtered_count_bounds`
- `CollatzMontmory.local_HL_factor`
- `CollatzMontmory.relative_limit_bounds`
- `CollatzMontmory.uniform_mixed_product`

## Portée enregistrée

Finite filtered twin-count bounds; a normalized-limit product theorem conditional on both stated limits and eventual nonzero base counts; relative-density bounds; exact Hardy-Littlewood local-factor algebra and uniform finite-product reduction. No proof of the existence or numerical value of C\_Montmory, Hardy-Littlewood, or infinitely many twin primes.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Transfer.Limits

/-! Conditional normalizations for filtered twin counts. The existence and
the proposed numerical value of a limiting coefficient are not asserted. -/
namespace CollatzMontmory
open Filter
open scoped Topology BigOperators Classical

theorem filtered_count_bounds (S : Finset ℕ) (M : ℕ → Prop) :
    0 ≤ TwinTransfer.realCount S (fun n => TwinTransfer.Twin n ∧ M n) ∧
    TwinTransfer.realCount S (fun n => TwinTransfer.Twin n ∧ M n) ≤
      TwinTransfer.realCount S TwinTransfer.Twin := by
  unfold TwinTransfer.realCount
  constructor
  · apply Finset.sum_nonneg
    intro n _
    split_ifs <;> norm_num
  · apply Finset.sum_le_sum
    intro n _
    by_cases h : TwinTransfer.Twin n <;> by_cases hm : M n <;> simp [h,hm]

theorem conditional_normalized_limit (N P scale : ℕ → ℝ) (rho H : ℝ)
    (hP : ∀ᶠ n in atTop, P n ≠ 0)
    (hrelative : Tendsto (fun n => N n/P n) atTop (𝓝 rho))
    (hbase : Tendsto (fun n => P n/scale n) atTop (𝓝 H)) :
    Tendsto (fun n => N n/scale n) atTop (𝓝 (rho*H)) := by
  apply (hrelative.mul hbase).congr'
  filter_upwards [hP] with n hn
  field_simp

theorem relative_limit_bounds (N P : ℕ → ℝ) (rho : ℝ)
    (h : ∀ᶠ n in atTop, 0 ≤ N n ∧ N n ≤ P n ∧ 0 < P n)
    (hrelative : Tendsto (fun n => N n/P n) atTop (𝓝 rho)) :
    0 ≤ rho ∧ rho ≤ 1 := by
  constructor
  · apply ge_of_tendsto hrelative
    filter_upwards [h] with n hn
    exact div_nonneg hn.1 (le_of_lt hn.2.2)
  · apply le_of_tendsto hrelative
    filter_upwards [h] with n hn
    exact (div_le_one hn.2.2).mpr hn.2.1

theorem local_HL_factor (q : ℝ) (hq : 2 < q) :
    (1-2/q)/(1-1/q)^2 = 1-1/(q-1)^2 := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q-1 ≠ 0 := by linarith
  field_simp
  ring

theorem uniform_mixed_product (S : Finset ℕ) (C₂ : ℝ)
    (hS : ∀ q ∈ S, 2 < q) :
    (2*C₂)*(∏ q ∈ S, (1-2/(q:ℝ))/(1-2/(q:ℝ))) = 2*C₂ := by
  have hprod : (∏ q ∈ S, (1-2/(q:ℝ))/(1-2/(q:ℝ))) = 1 := by
    apply Finset.prod_eq_one
    intro q hq
    apply div_self
    have hqr : (2:ℝ) < q := by exact_mod_cast hS q hq
    have h : 2/(q:ℝ) < 1 := (div_lt_one (by linarith)).mpr hqr
    linarith
  rw [hprod,mul_one]

end CollatzMontmory
````
