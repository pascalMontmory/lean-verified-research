# Montmory/Series — source et preuves en Markdown

[Source Lean](Series.lean) · [Formules et portée](../../docs/montmory-riemann.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `0a8032d78d0c3006fb1a96900908f7126a95020354203392b3528eb51f1e76e8`.
- Déclarations de ce fichier dans le catalogue : **10**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `Montmory.Fnat_one_eq_M`
- `Montmory.M_eq_Tnat_expansion`
- `Montmory.expansionTerm_abs_le`
- `Montmory.expansionTerm_hasSum`
- `Montmory.expansion_column_sum`
- `Montmory.summable_Tnat_expansion_abs`
- `Montmory.summable_Tnat_terms`
- `Montmory.summable_expansion`
- `Montmory.summable_expansion_abs`
- `Montmory.twinPrime_three_le`

## Portée enregistrée

Elementary twin-prime series convergence and tail bounds, integer series identities, Collatz/Farey arithmetic and projection obstructions. No proof of RH, Hardy–Littlewood, infinitude of twin primes, global Collatz convergence or cryptanalytic speedup.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Montmory.Basic

namespace Montmory

/-- The twin-prime Dirichlet series evaluated at natural integer exponents. -/
noncomputable def Tnat (q : ℕ) : ℝ :=
  ∑' p : ℕ, if TwinPrime p then 1 / (p : ℝ) ^ q else 0

/-- The function `F` at natural integer exponents. -/
noncomputable def Fnat (q : ℕ) : ℝ :=
  ∑' p : ℕ, if TwinPrime p then 1 / ((p : ℝ) ^ q * ((p : ℝ) + 2)) else 0

theorem Fnat_one_eq_M : Fnat 1 = M := by
  simp only [Fnat, M, term, pow_one]

noncomputable def expansionTerm (p k : ℕ) : ℝ :=
  if TwinPrime p then (-2 : ℝ) ^ k / (p : ℝ) ^ (k + 2) else 0

theorem twinPrime_three_le {p : ℕ} (hp : TwinPrime p) : 3 ≤ p := by
  have htwo := hp.1.two_le
  have hne : p ≠ 2 := by
    intro h
    have hfour := hp.2
    rw [h] at hfour
    exact (by decide : ¬ Nat.Prime 4) hfour
  omega

theorem expansionTerm_hasSum (p : ℕ) : HasSum (expansionTerm p) (term p) := by
  change HasSum (fun k => expansionTerm p k) (term p)
  by_cases hp : TwinPrime p
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast twinPrime_three_le hp
    simpa only [expansionTerm, term, if_pos hp] using
      (kernel_hasSum (x := p) (by linarith))
  · simp only [expansionTerm, term, if_neg hp]
    exact hasSum_zero

/-- A product majorant makes the exchange of the two infinite sums legitimate. -/
theorem expansionTerm_abs_le (p k : ℕ) :
    |expansionTerm p k| ≤ (1 / (p : ℝ) ^ 2) * (2 / 3 : ℝ) ^ k := by
  unfold expansionTerm
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast twinPrime_three_le hp
    have heq : (-2 : ℝ) ^ k / (p : ℝ) ^ (k + 2) =
        (1 / (p : ℝ) ^ 2) * ((-2 : ℝ) / p) ^ k := by
      rw [div_pow, pow_add]
      ring
    have hr : |(-2 : ℝ) / p| ≤ (2 / 3 : ℝ) := by
      simp only [abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (show (0 : ℝ) ≤ p from Nat.cast_nonneg p)]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp3
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (p : ℝ) ^ 2), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left (abs_nonneg _) hr k) (by positivity)
  · simp only [abs_zero]
    positivity

theorem summable_expansion_abs :
    Summable (fun z : ℕ × ℕ => |expansionTerm z.1 z.2|) := by
  have hgeom : Summable (fun k : ℕ => (2 / 3 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  have hpower : Summable (fun p : ℕ => 1 / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))
  have hprod : Summable (fun z : ℕ × ℕ => (1 / (z.1 : ℝ) ^ 2) * (2 / 3 : ℝ) ^ z.2) := by
    apply (summable_prod_of_nonneg
      (f := fun z : ℕ × ℕ => (1 / (z.1 : ℝ) ^ 2) * (2 / 3 : ℝ) ^ z.2)
      (fun z => by positivity)).mpr
    constructor
    · intro p
      exact hgeom.mul_left (1 / (p : ℝ) ^ 2)
    · simpa only [tsum_mul_left] using hpower.mul_right (∑' k : ℕ, (2 / 3 : ℝ) ^ k)
  exact Summable.of_nonneg_of_le (fun z => abs_nonneg _) (fun z => expansionTerm_abs_le z.1 z.2) hprod

theorem summable_expansion : Summable (Function.uncurry expansionTerm) := by
  exact (show Summable (fun z : ℕ × ℕ => ‖expansionTerm z.1 z.2‖) from
    by simpa only [Real.norm_eq_abs] using summable_expansion_abs).of_norm

theorem summable_Tnat_terms (k : ℕ) :
    Summable (fun p : ℕ => if TwinPrime p then 1 / (p : ℝ) ^ (k + 2) else 0) := by
  have hcol := summable_expansion.prod_symm.prod_factor k
  have heq : (fun p : ℕ => expansionTerm p k) =
      (fun p : ℕ => (-2 : ℝ) ^ k * (if TwinPrime p then 1 / (p : ℝ) ^ (k + 2) else 0)) := by
    funext p
    unfold expansionTerm
    split_ifs <;> simp [div_eq_mul_inv]
  change Summable (fun p => expansionTerm p k) at hcol
  rw [heq] at hcol
  exact (summable_mul_left_iff (pow_ne_zero k (by norm_num : (-2 : ℝ) ≠ 0))).mp hcol

theorem expansion_column_sum (k : ℕ) :
    (∑' p : ℕ, expansionTerm p k) = (-2 : ℝ) ^ k * Tnat (k + 2) := by
  unfold Tnat
  rw [← tsum_mul_left]
  apply tsum_congr
  intro p
  unfold expansionTerm
  split_ifs <;> simp [div_eq_mul_inv]

theorem summable_Tnat_expansion_abs :
    Summable (fun k : ℕ => |(-2 : ℝ) ^ k * Tnat (k + 2)|) := by
  have hcols : Summable (fun k : ℕ => ∑' p : ℕ, |expansionTerm p k|) :=
    ((summable_prod_of_nonneg
      (f := fun z : ℕ × ℕ => |expansionTerm z.2 z.1|)
      (fun z => abs_nonneg _)).mp summable_expansion_abs.prod_symm).2
  apply Summable.of_nonneg_of_le (fun k => abs_nonneg _) _ hcols
  intro k
  rw [← expansion_column_sum]
  have hk : Summable (fun p : ℕ => ‖expansionTerm p k‖) := by
    simpa only [Real.norm_eq_abs] using summable_expansion_abs.prod_symm.prod_factor k
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hk

/-- Exact identity; no assumption about the infinity or density of twin primes. -/
theorem M_eq_Tnat_expansion : M = ∑' k : ℕ, (-2 : ℝ) ^ k * Tnat (k + 2) := by
  calc
    M = ∑' p : ℕ, ∑' k : ℕ, expansionTerm p k := by
      exact tsum_congr (fun p => (expansionTerm_hasSum p).tsum_eq.symm)
    _ = ∑' k : ℕ, ∑' p : ℕ, expansionTerm p k := (tsum_comm summable_expansion).symm
    _ = ∑' k : ℕ, (-2 : ℝ) ^ k * Tnat (k + 2) := tsum_congr expansion_column_sum

end Montmory
````
