# PRNG/FlowMSE — source et preuves en Markdown

[Source Lean](FlowMSE.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `2cf67a1b9121bb97c549ff71274d76aad471f642793a4d4d0ff7d5954db1744a`.
- Déclarations de ce fichier dans le catalogue : **7**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `PRNG.FlowMSE.cross_bound`
- `PRNG.FlowMSE.diagonal_bound`
- `PRNG.FlowMSE.marginal_bias`
- `PRNG.FlowMSE.mean_bias_bound`
- `PRNG.FlowMSE.mse_all_pairs_bound`
- `PRNG.FlowMSE.mse_expansion`
- `PRNG.FlowMSE.rectangle_product_bounds`

## Portée enregistrée

Full finite seed-law mean-bias and MSE guarantees using every marginal and every ordered off-diagonal time-pair total-variation distance to the reference product law. No Markov or stationarity assumption; diagnostics do not automatically bound these distances.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.LawOperations
import PRNG.ReplicatedEstimates

/-! TACM 2.0 T9 for an arbitrary finite seed law and a finite time horizon.
All time-pair laws enter the bound. No stationarity, Markov property or
independence is assumed of the generated flow. -/
open scoped BigOperators
namespace PRNG.FlowMSE
open FiniteLaw

theorem rectangle_product_bounds (A B x y : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : -A ≤ x ∧ x ≤ B) (hy : -A ≤ y ∧ y ≤ B) :
    -A*B ≤ x*y ∧ x*y ≤ A^2+B^2 := by
  have hx2 : x^2 ≤ A^2+B^2 := by
    rcases le_total 0 x with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hB h), sq_nonneg A]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ A+x) (by linarith : 0 ≤ A-x), sq_nonneg B]
  have hy2 : y^2 ≤ A^2+B^2 := by
    rcases le_total 0 y with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (add_nonneg hB h), sq_nonneg A]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ A+y) (by linarith : 0 ≤ A-y), sq_nonneg B]
  constructor
  · rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
    · nlinarith [mul_nonneg hx0 hy0, mul_nonneg hA hB]
    · nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ y+A),
        mul_nonneg hA (sub_nonneg.mpr hx.2)]
    · nlinarith [mul_nonneg hy0 (by linarith : 0 ≤ x+A),
        mul_nonneg hA (sub_nonneg.mpr hy.2)]
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos hx0 hy0, mul_nonneg hA hB]
  · nlinarith [sq_nonneg (x-y)]

noncomputable def estimate {α β : Type*} {n : ℕ}
    (U : Fin n → α → β) (f : β → ℝ) (s : α) : ℝ := (∑ i, f (U i s))/n

noncomputable def marginalError {α β : Type*} [Fintype α] [Fintype β]
    {n : ℕ} (μ : Law α) (ν : Law β) (U : Fin n → α → β) (i : Fin n) : ℝ :=
  tv (map μ (U i)) ν

noncomputable def pairError {α β : Type*} [Fintype α] [Fintype β]
    {n : ℕ} (μ : Law α) (ν : Law β) (U : Fin n → α → β) (i j : Fin n) : ℝ :=
  tv (map μ (fun s => (U i s, U j s))) (product ν ν)

theorem marginal_bias {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (ν : Law β) (U : α → β) (f : β → ℝ) (a b : ℝ)
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) :
    |expectation μ (fun s => f (U s))-expectation ν f| ≤ (b-a)*tv (map μ U) ν := by
  rw [← expectation_map]
  exact expectation_tv_bound _ _ _ a b ha hb

theorem mean_bias_bound {α β : Type*} [Fintype α] [Fintype β]
    {n : ℕ} (hn : 0 < n) (μ : Law α) (ν : Law β)
    (U : Fin n → α → β) (f : β → ℝ) (a b : ℝ)
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) :
    |expectation μ (estimate U f)-expectation ν f| ≤
      (b-a)/(n:ℝ) * ∑ i, marginalError μ ν U i := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have he : expectation μ (estimate U f)-expectation ν f =
      (∑ i, (expectation μ (fun s => f (U i s))-expectation ν f))/(n:ℝ) := by
    have hf : estimate U f = (fun s => (1/(n:ℝ)) * ∑ i, f (U i s)) := by
      funext s
      unfold estimate
      ring
    rw [hf, expectation_smul, expectation_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [he, abs_div, abs_of_pos hnR]
  calc
    _ ≤ (∑ i, |expectation μ (fun s => f (U i s))-expectation ν f|)/(n:ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hnR.le
    _ ≤ (∑ i, (b-a)*marginalError μ ν U i)/(n:ℝ) := by
      apply div_le_div_of_nonneg_right _ hnR.le
      exact Finset.sum_le_sum fun i _ => marginal_bias μ ν (U i) f a b ha hb
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem diagonal_bound {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (ν : Law β) (U : α → β) (f : β → ℝ) (a b : ℝ)
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) :
    expectation μ (fun s => (f (U s)-expectation ν f)^2) ≤
      variance ν f + (b-a)^2*tv (map μ U) ν := by
  have hm := expectation_bounds ν f a b ha hb
  have hs : ∀ x, (f x-expectation ν f)^2 ≤ (b-a)^2 := by
    intro x
    have h1 : 0 ≤ (b-a)-(f x-expectation ν f) := by linarith [hb x, hm.1]
    have h2 : 0 ≤ (b-a)+(f x-expectation ν f) := by linarith [ha x, hm.2]
    nlinarith [mul_nonneg h1 h2]
  have h := expectation_tv_bound (map μ U) ν (fun x => (f x-expectation ν f)^2)
    0 ((b-a)^2) (fun x => sq_nonneg _) hs
  rw [expectation_map] at h
  change |expectation μ (fun s => (f (U s)-expectation ν f)^2)-variance ν f| ≤ _ at h
  have hh := (abs_le.mp h).2
  linarith

theorem cross_bound {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (ν : Law β) (U V : α → β) (f : β → ℝ) (a b : ℝ)
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) :
    expectation μ (fun s => (f (U s)-expectation ν f)*(f (V s)-expectation ν f)) ≤
      (b-a)^2*tv (map μ (fun s => (U s,V s))) (product ν ν) := by
  have hm := expectation_bounds ν f a b ha hb
  let A := expectation ν f-a
  let B := b-expectation ν f
  have hA : 0 ≤ A := sub_nonneg.mpr hm.1
  have hB : 0 ≤ B := sub_nonneg.mpr hm.2
  have hbnd : ∀ z : β × β,
      -A*B ≤ (f z.1-expectation ν f)*(f z.2-expectation ν f) ∧
      (f z.1-expectation ν f)*(f z.2-expectation ν f) ≤ A^2+B^2 := by
    intro z
    apply rectangle_product_bounds A B _ _ hA hB
    · exact ⟨by dsimp [A]; linarith [ha z.1], by dsimp [B]; linarith [hb z.1]⟩
    · exact ⟨by dsimp [A]; linarith [ha z.2], by dsimp [B]; linarith [hb z.2]⟩
  have h := expectation_tv_bound (map μ (fun s => (U s,V s))) (product ν ν)
    (fun z => (f z.1-expectation ν f)*(f z.2-expectation ν f))
    (-A*B) (A^2+B^2) (fun z => (hbnd z).1) (fun z => (hbnd z).2)
  rw [expectation_map, expectation_product ν ν
    (fun x => f x-expectation ν f) (fun x => f x-expectation ν f),
    centered_expectation_zero, mul_zero, sub_zero] at h
  have hh := (abs_le.mp h).2
  have hw : A^2+B^2-(-A*B) ≤ (b-a)^2 := by
    have he : A+B = b-a := by dsimp [A,B]; ring
    nlinarith [mul_nonneg hA hB]
  exact hh.trans (mul_le_mul_of_nonneg_right hw (tv_nonneg _ _))

theorem mse_expansion {α β : Type*} [Fintype α] {n : ℕ} (hn : 0 < n)
    (μ : Law α) (U : Fin n → α → β) (f : β → ℝ) (I : ℝ) :
    expectation μ (fun s => (estimate U f s-I)^2) =
      (∑ i, ∑ j, expectation μ (fun s => (f (U i s)-I)*(f (U j s)-I)))/(n:ℝ)^2 := by
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hf : (fun s => (estimate U f s-I)^2) =
      (fun s => (1/(n:ℝ)^2)*(∑ i, ∑ j, (f (U i s)-I)*(f (U j s)-I))) := by
    funext s
    have he : estimate U f s-I = (∑ i, (f (U i s)-I))/(n:ℝ) := by
      unfold estimate
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [he, div_pow]
    have hs : (∑ i, (f (U i s)-I))^2 = ∑ i, ∑ j, (f (U i s)-I)*(f (U j s)-I) := by
      rw [pow_two, Finset.sum_mul_sum]
    rw [hs]
    ring
  rw [hf, expectation_smul]
  simp_rw [expectation_sum]
  ring

noncomputable def errorBudget {α β : Type*} [Fintype α] [Fintype β]
    {n : ℕ} (μ : Law α) (ν : Law β) (U : Fin n → α → β) : ℝ :=
  (∑ i, marginalError μ ν U i) + ∑ i, ∑ j, if i = j then 0 else pairError μ ν U i j

/-- Full finite-law MSE guarantee, using every ordered off-diagonal time pair. -/
theorem mse_all_pairs_bound {α β : Type*} [Fintype α] [Fintype β]
    {n : ℕ} (hn : 0 < n) (μ : Law α) (ν : Law β)
    (U : Fin n → α → β) (f : β → ℝ) (a b : ℝ)
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) :
    expectation μ (fun s => (estimate U f s-expectation ν f)^2) ≤
      variance ν f/(n:ℝ) + (b-a)^2/(n:ℝ)^2 * errorBudget μ ν U := by
  classical
  have hpair : ∀ i j : Fin n,
      expectation μ (fun s => (f (U i s)-expectation ν f)*(f (U j s)-expectation ν f)) ≤
        (if i = j then variance ν f else 0) + (b-a)^2 *
          ((if i = j then marginalError μ ν U i else 0) +
           (if i = j then 0 else pairError μ ν U i j)) := by
    intro i j
    by_cases h : i = j
    · subst j
      simpa [pow_two, marginalError] using diagonal_bound μ ν (U i) f a b ha hb
    · simpa [h, pairError] using cross_bound μ ν (U i) (U j) f a b ha hb
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpair i j))
  have he : (∑ i : Fin n, ∑ j : Fin n,
      ((if i = j then variance ν f else 0) + (b-a)^2 *
       ((if i = j then marginalError μ ν U i else 0) +
        (if i = j then 0 else pairError μ ν U i j)))) =
      (n:ℝ)*variance ν f + (b-a)^2*errorBudget μ ν U := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, errorBudget, mul_add]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [he] at hs
  rw [mse_expansion hn]
  have h := div_le_div_of_nonneg_right hs (sq_nonneg (n:ℝ))
  have hr : ((n:ℝ)*variance ν f+(b-a)^2*errorBudget μ ν U)/(n:ℝ)^2 =
      variance ν f/(n:ℝ)+(b-a)^2/(n:ℝ)^2*errorBudget μ ν U := by
    field_simp
    ring
  rwa [hr] at h

end PRNG.FlowMSE
````
