# Transfer/Interpolation — source et preuves en Markdown

[Source Lean](Interpolation.lean) · [Formules et portée](../../docs/filtered-twin-primes.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `161eede3f8c2f8eae34f7fea0d219b5db3ffada02d87251a8d73a8ce4fbb2c59`.
- Déclarations de ce fichier dans le catalogue : **9**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `TwinTransfer.interpolation_missing_joint_term`
- `TwinTransfer.interpolation_unique`
- `TwinTransfer.sample_polynomials`
- `TwinTransfer.sievePolynomial_degree`
- `TwinTransfer.sievePolynomial_eval_one`
- `TwinTransfer.sievePolynomial_eval_zero`
- `TwinTransfer.sievePolynomial_eval_zero_twins`
- `TwinTransfer.survival_on_primeTests`
- `TwinTransfer.violationCount_eq_zero`

## Portée enregistrée

Exact counting polynomial, degree, primality link, interpolation uniqueness and a missing joint-term counterexample.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Transfer.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative

namespace TwinTransfer
open scoped BigOperators Classical
noncomputable section
open Polynomial

def violationCount (Q : Finset ℕ) (n : ℕ) : ℕ :=
  (Q.filter (fun q => q ∣ n ∨ q ∣ n+2)).card

/-- At T=0 only assignments with no violated prime constraint survive. -/
def sievePolynomial (S Q : Finset ℕ) (W : ℕ → Prop) : ℚ[X] :=
  ∑ n ∈ S.filter W, X ^ violationCount Q n

def primeTests (z : ℕ) : Finset ℕ := (Finset.range (z+1)).filter Nat.Prime

theorem survival_on_primeTests (z n : ℕ) :
    (∀ q ∈ primeTests z, ¬q ∣ n ∧ ¬q ∣ n+2) ↔ Survives z n := by
  constructor
  · intro h q hq hqz
    exact h q (by simp [primeTests, hq, Nat.lt_succ_iff.mpr hqz])
  · intro h q hq
    have hm : q < z+1 ∧ Nat.Prime q := by simpa [primeTests] using hq
    exact h q hm.2 (by omega)

theorem violationCount_eq_zero (Q : Finset ℕ) (n : ℕ) :
    violationCount Q n = 0 ↔ ∀ q ∈ Q, ¬ q ∣ n ∧ ¬ q ∣ n+2 := by
  simp [violationCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    not_or]

theorem sievePolynomial_eval_zero (S Q : Finset ℕ) (W : ℕ → Prop) :
    (sievePolynomial S Q W).eval 0 =
      ∑ n ∈ S.filter W, if (∀ q ∈ Q, ¬q ∣ n ∧ ¬q ∣ n+2) then (1 : ℚ) else 0 := by
  simp only [sievePolynomial, eval_finset_sum, eval_pow, eval_X]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : violationCount Q n = 0
  · rw [if_pos ((violationCount_eq_zero Q n).mp h), h]
    norm_num
  · have hn := mt (violationCount_eq_zero Q n).mpr h
    simp [h, hn]

theorem sievePolynomial_degree (S Q : Finset ℕ) (W : ℕ → Prop) :
    (sievePolynomial S Q W).natDegree ≤ Q.card := by
  unfold sievePolynomial
  apply natDegree_sum_le_of_forall_le
  intro n _
  simpa only [natDegree_X_pow] using (Finset.card_filter_le Q
    (fun q => q ∣ n ∨ q ∣ n+2))

theorem sievePolynomial_eval_one (S Q : Finset ℕ) (W : ℕ → Prop) :
    (sievePolynomial S Q W).eval 1 = (S.filter W).card := by
  simp only [sievePolynomial, eval_finset_sum, eval_pow, eval_X, one_pow,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The zero evaluation is the actual filtered twin-prime count on this interval. -/
theorem sievePolynomial_eval_zero_twins (S : Finset ℕ) (W : ℕ → Prop)
    {z : ℕ} (hz : 2 ≤ z)
    (hS : ∀ n ∈ S, z < n ∧ n+2 ≤ z*z) :
    (sievePolynomial S (primeTests z) W).eval 0 =
      ∑ n ∈ S.filter W, if Twin n then (1 : ℚ) else 0 := by
  rw [sievePolynomial_eval_zero]
  apply Finset.sum_congr rfl
  intro n hn
  have h := hS n (Finset.mem_filter.mp hn).1
  have heq : (∀ q ∈ primeTests z, ¬q ∣ n ∧ ¬q ∣ n+2) ↔ Twin n :=
    (survival_on_primeTests z n).trans (twin_iff_survives hz h.1 h.2).symm
  by_cases ht : Twin n
  · rw [if_pos (heq.mpr ht), if_pos ht]
  · rw [if_neg (mt heq.mp ht), if_neg ht]

theorem sample_polynomials :
    sievePolynomial sampleA {3,5} (fun _ => True) = 1 + X^2 ∧
    sievePolynomial sampleB {3,5} (fun _ => True) = (2 : ℚ[X])*X := by
  norm_num [sievePolynomial, sampleA, sampleB, violationCount,
    Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert]
  ring

/-- k+1 distinct evaluations determine a degree-at-most-k polynomial. -/
theorem interpolation_unique (p q : ℚ[X]) (d : ℕ) (points : Finset ℚ)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hcard : d < points.card)
    (hvals : ∀ t ∈ points, p.eval t = q.eval t) : p = q := by
  by_contra hne
  have hsub : p-q ≠ 0 := sub_ne_zero.mpr hne
  have hroots : points.card ≤ (p-q).natDegree := by
    apply card_le_degree_of_subset_roots
    intro t ht
    apply (mem_roots hsub).mpr
    change (p-q).eval t = 0
    rw [eval_sub, hvals t ht, sub_self]
  have hdegree : (p-q).natDegree ≤ d :=
    le_trans (natDegree_sub_le p q) (max_le hp hq)
  omega

/-- Even the value and first derivative at 1 leave the joint zero count undetermined. -/
theorem interpolation_missing_joint_term :
    let p := sievePolynomial sampleA {3,5} (fun _ => True)
    let q := sievePolynomial sampleB {3,5} (fun _ => True)
    p.eval 1 = q.eval 1 ∧ p.derivative.eval 1 = q.derivative.eval 1 ∧
      p.eval 0 ≠ q.eval 0 := by
  dsimp
  rw [sample_polynomials.1, sample_polynomials.2]
  norm_num [derivative_add, derivative_pow, derivative_mul]

end
end TwinTransfer
````
