# PRNG/Pearson — source et preuves en Markdown

[Source Lean](Pearson.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `a2e718c4bb81e6d151c9edaa8c52fba8bf2173ee211af86bd25446a37670adfc`.
- Déclarations de ce fichier dans le catalogue : **7**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `PRNG.Pearson.expansion`
- `PRNG.Pearson.expectation_from_count_moments`
- `PRNG.Pearson.frequency_identity`
- `PRNG.Pearson.l1_squared_le_uniform_pearson`
- `PRNG.Pearson.nonneg`
- `PRNG.Pearson.uniform_expansion`
- `PRNG.Pearson.zero_iff`

## Portée enregistrée

Pearson statistic nonnegativity, zero characterization with strictly positive expectations, expansions, frequency scaling and empirical L1 discrepancy bound. Expected statistic q-1 is conditional on explicit count moments. No chi-square convergence, p-value calibration or unknown stream-law bound.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.LawOperations
import Mathlib.Tactic.FieldSimp

/-! Pearson histogram identities. No chi-square limit theorem, Gaussian
sample-variance law or floating-point survival function is asserted. -/
open scoped BigOperators
namespace PRNG.Pearson

noncomputable def statistic {ι : Type*} [Fintype ι] (counts expected : ι → ℝ) : ℝ :=
  ∑ i, (counts i-expected i)^2/expected i

theorem nonneg {ι : Type*} [Fintype ι] (c e : ι → ℝ) (he : ∀ i, 0 ≤ e i) :
    0 ≤ statistic c e := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (he i)

theorem zero_iff {ι : Type*} [Fintype ι] (c e : ι → ℝ) (he : ∀ i, 0 < e i) :
    statistic c e = 0 ↔ c = e := by
  constructor
  · intro h
    funext i
    have hi : (c i-e i)^2/e i ≤ statistic c e :=
      Finset.single_le_sum (fun j _ => div_nonneg (sq_nonneg (c j-e j)) (he j).le) (Finset.mem_univ i)
    rw [h] at hi
    have hi' : (c i-e i)^2 ≤ 0 := (div_le_iff (he i)).mp hi |>.trans_eq (zero_mul _)
    nlinarith [sq_nonneg (c i-e i)]
  · intro h
    subst e
    simp [statistic]

theorem expansion {ι : Type*} [Fintype ι] (c e : ι → ℝ) (he : ∀ i, e i ≠ 0) :
    statistic c e = (∑ i, c i^2/e i) - 2*(∑ i, c i) + ∑ i, e i := by
  unfold statistic
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [he i]
  ring

theorem uniform_expansion {q : ℕ} (hq : 0 < q) (c : Fin q → ℝ) (N : ℝ)
    (hN : N ≠ 0) (ht : ∑ i, c i = N) :
    statistic c (fun _ => N/q) = (q:ℝ)/N*(∑ i, c i^2)-N := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  rw [expansion c (fun _ => N/q) (fun _ => div_ne_zero hN hq0), ht]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_div]
  field_simp
  ring

/-- Converting counts to frequencies changes Pearson's statistic by N. -/
theorem frequency_identity {q : ℕ} (hq : 0 < q) (c : Fin q → ℝ) (N : ℝ)
    (hN : N ≠ 0) :
    statistic c (fun _ => N/q) = N*statistic (fun i => c i/N) (fun _ => 1/q) := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  unfold statistic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

/-- Exact first moment from explicit count moments; the moment hypotheses
must be established separately for the sampling model. -/
theorem expectation_from_count_moments {α : Type*} [Fintype α] {q : ℕ}
    (hq : 0 < q) (μ : PRNG.FiniteLaw.Law α) (C : α → Fin q → ℝ)
    (N : ℝ) (hN : N ≠ 0)
    (hm : ∀ i, PRNG.FiniteLaw.expectation μ (fun s => (C s i-N/q)^2) =
      N/q*(1-1/q)) :
    PRNG.FiniteLaw.expectation μ (fun s => statistic (C s) (fun _ => N/q)) = q-1 := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  unfold statistic
  rw [PRNG.FiniteLaw.expectation_sum]
  have he : ∀ i, PRNG.FiniteLaw.expectation μ
      (fun s => (C s i-N/q)^2/(N/q)) = 1-1/q := by
    intro i
    simp only [div_eq_mul_inv, mul_comm _ (N*(q:ℝ)⁻¹)⁻¹,
      PRNG.FiniteLaw.expectation_smul]
    rw [show (fun s => (C s i-N*(q:ℝ)⁻¹)^2) = (fun s => (C s i-N/q)^2) by rfl, hm i]
    field_simp
    ring
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- A histogram discrepancy bound, not a bound on the unknown generator law. -/
theorem l1_squared_le_uniform_pearson {q : ℕ} (p : Fin q → ℝ) :
    (∑ i, |p i-1/(q:ℝ)|)^2 ≤ statistic p (fun _ => 1/q) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |p i-1/(q:ℝ)|) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sq_abs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  have he : statistic p (fun _ => 1/q) = (∑ i, (p i-1/(q:ℝ))^2)*(q:ℝ) := by
    simp [statistic, div_div, div_eq_mul_inv, ← Finset.sum_mul]
  rwa [he]

end PRNG.Pearson
````
