# SpectralTransfer — source et preuves en Markdown

[Source Lean](SpectralTransfer.lean) · [Formules et portée](../docs/spectral-transfer.md) · [Reçu de vérification](../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `78abe0ae27d4a97b8f9a2ddb1c1d46b217f43f400afdf6ff4ab02d5328547f7d`.
- Déclarations de ce fichier dans le catalogue : **25**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `SpectralTransfer.contamination_no_exponential_bound`
- `SpectralTransfer.contamination_uniformly_small`
- `SpectralTransfer.effective_rate_derivative`
- `SpectralTransfer.finite_effective_rate_derivative`
- `SpectralTransfer.finite_rate_derivative_eq_neg_variance`
- `SpectralTransfer.four_samples_do_not_determine_exponential_decay`
- `SpectralTransfer.four_samples_equal`
- `SpectralTransfer.gapless_le_one`
- `SpectralTransfer.gapless_no_exponential_bound`
- `SpectralTransfer.gapless_not_summable`
- `SpectralTransfer.gapless_positive`
- `SpectralTransfer.moment_derivative`
- `SpectralTransfer.node_bounds`
- `SpectralTransfer.normalized_balance`
- `SpectralTransfer.support_endpoint_lower_bound`
- `SpectralTransfer.support_polynomial_nonneg`
- `SpectralTransfer.support_polynomial_sum`
- `SpectralTransfer.tilted_moment`
- `SpectralTransfer.tilted_weight_normalized`
- `SpectralTransfer.twoMode_contraction`
- `SpectralTransfer.twoMode_exponential_bound`
- `SpectralTransfer.twoMode_nonneg`
- `SpectralTransfer.variance_eq_second_moment`
- `SpectralTransfer.variance_nonneg`
- `SpectralTransfer.zero_variance_forces_supported_mode`

## Portée enregistrée

Finite spectral identities and counterexamples to inferring a positive spectral gap from finitely many moments. No resolution of Riemann, Yang–Mills or Navier–Stokes.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace SpectralTransfer

open scoped BigOperators
set_option format.width 240

/-- Normalized weighted mean, for a finite set of modes. -/
noncomputable def mean {ι : Type*} (s : Finset ι) (p e : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * e i

/-- Variance is a sum of nonnegative terms when the weights are nonnegative. -/
noncomputable def variance {ι : Type*} (s : Finset ι) (p e : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * (e i - mean s p e) ^ 2

theorem variance_nonneg {ι : Type*} (s : Finset ι) (p e : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) : 0 ≤ variance s p e := by
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))

theorem variance_eq_second_moment {ι : Type*} (s : Finset ι) (p e : ι → ℝ)
    (hp : ∑ i ∈ s, p i = 1) :
    variance s p e = (∑ i ∈ s, p i * e i ^ 2) - (mean s p e) ^ 2 := by
  have hexpand : variance s p e =
      (∑ i ∈ s, p i * e i ^ 2) -
        2 * mean s p e * (∑ i ∈ s, p i * e i) +
        (mean s p e) ^ 2 * (∑ i ∈ s, p i) := by
    unfold variance
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hexpand, hp]
  change _ - 2 * mean s p e * mean s p e + mean s p e ^ 2 * 1 = _
  ring

/-- Boundary exception: zero variance identifies every mode with positive weight. -/
theorem zero_variance_forces_supported_mode {ι : Type*} (s : Finset ι) (p e : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hv : variance s p e = 0)
    (i : ι) (hi : i ∈ s) (hpi : 0 < p i) : e i = mean s p e := by
  have hle : p i * (e i - mean s p e) ^ 2 ≤ variance s p e :=
    Finset.single_le_sum (fun j hj => mul_nonneg (hp j hj)
      (sq_nonneg (e j - mean s p e))) hi
  rw [hv] at hle
  have hz : (e i - mean s p e) ^ 2 = 0 := by
    by_contra hne
    have hsq : 0 < (e i - mean s p e) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    exact (not_lt_of_ge hle) (mul_pos hpi hsq)
  nlinarith

/-- Algebraic quotient identity. It also applies to nonlinear energy balances,
provided their numerator and denominator derivatives have actually been proved. -/
theorem normalized_balance {K N : ℝ → ℝ} {t ν S T F G : ℝ}
    (hK : HasDerivAt K (-2 * ν * N t + 2 * F) t)
    (hN : HasDerivAt N (-2 * ν * S + 2 * T + 2 * G) t)
    (hpos : K t ≠ 0) :
    HasDerivAt (fun x => N x / K x)
      (-2 * ν * (S / K t - (N t / K t) ^ 2) +
        2 * T / K t + 2 * (G - (N t / K t) * F) / K t) t := by
  convert hN.div hK hpos using 1
  field_simp
  ring

/-- The continuous logarithmic-rate identity from two moment derivative identities.
This theorem does not assume or prove a Yang--Mills realization. -/
theorem effective_rate_derivative {Z N : ℝ → ℝ} {t S : ℝ}
    (hZ : HasDerivAt Z (-N t) t) (hN : HasDerivAt N (-S) t)
    (hpos : Z t ≠ 0) :
    HasDerivAt (fun x => N x / Z x)
      (-(S / Z t - (N t / Z t) ^ 2)) t := by
  convert hN.div hZ hpos using 1
  field_simp
  ring

/-- Finite positive exponential mixtures: no interchange of an infinite sum
or integral and a derivative is used. -/
noncomputable def moment {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, w i * e i ^ k * Real.exp (-(t * e i))

theorem moment_derivative {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (moment s w e k) (-(moment s w e (k + 1) t)) t := by
  have hterm (i : ι) :
      HasDerivAt (fun x => w i * e i ^ k * Real.exp (-(x * e i)))
        (-(w i * e i ^ (k + 1) * Real.exp (-(t * e i)))) t := by
    convert ((((hasDerivAt_id t).mul_const (e i)).neg).exp).const_mul
      (w i * e i ^ k) using 1
    simp only [pow_succ, id_eq]
    ring
  simpa only [moment, Finset.sum_neg_distrib] using
    (HasDerivAt.sum (u := s) (fun i _ => hterm i))

theorem finite_effective_rate_derivative {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (t : ℝ) (hpos : moment s w e 0 t ≠ 0) :
    HasDerivAt (fun x => moment s w e 1 x / moment s w e 0 x)
      (-(moment s w e 2 t / moment s w e 0 t -
        (moment s w e 1 t / moment s w e 0 t) ^ 2)) t := by
  exact effective_rate_derivative (moment_derivative s w e 0 t)
    (moment_derivative s w e 1 t) hpos

noncomputable def tiltedWeight {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (t : ℝ) (i : ι) : ℝ :=
  w i * Real.exp (-(t * e i)) / moment s w e 0 t

theorem tilted_weight_normalized {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (t : ℝ) (hpos : moment s w e 0 t ≠ 0) :
    (∑ i ∈ s, tiltedWeight s w e t i) = 1 := by
  simp only [tiltedWeight, ← Finset.sum_div]
  have hzero : (∑ i ∈ s, w i * Real.exp (-(t * e i))) = moment s w e 0 t := by
    simp [moment]
  rw [hzero, div_self hpos]

theorem tilted_moment {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (t : ℝ) (k : ℕ) :
    (∑ i ∈ s, tiltedWeight s w e t i * e i ^ k) =
      moment s w e k t / moment s w e 0 t := by
  rw [moment, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold tiltedWeight
  ring

/-- Fully instantiated finite-spectrum derivative equals minus the variance. -/
theorem finite_rate_derivative_eq_neg_variance {ι : Type*} (s : Finset ι)
    (w e : ι → ℝ) (t : ℝ) (hpos : moment s w e 0 t ≠ 0) :
    HasDerivAt (fun x => moment s w e 1 x / moment s w e 0 x)
      (-(variance s (tiltedWeight s w e t) e)) t := by
  rw [variance_eq_second_moment s _ e (tilted_weight_normalized s w e t hpos)]
  have hm : mean s (tiltedWeight s w e t) e = moment s w e 1 t / moment s w e 0 t := by
    simpa [mean] using tilted_moment s w e t 1
  rw [tilted_moment s w e t 2, hm]
  exact finite_effective_rate_derivative s w e t hpos

/-- Two-point Gaussian quadrature nodes on [0,1]. -/
noncomputable def nodeMinus : ℝ := (1 - Real.sqrt 3 / 3) / 2
noncomputable def nodePlus : ℝ := (1 + Real.sqrt 3 / 3) / 2

noncomputable def twoMode (n : ℕ) : ℝ := (nodeMinus ^ n + nodePlus ^ n) / 2
noncomputable def gapless (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem node_bounds : 0 < nodeMinus ∧ nodeMinus ≤ nodePlus ∧ nodePlus < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  dsimp [nodeMinus, nodePlus]
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem four_samples_equal (n : ℕ) (hn : n ≤ 3) : twoMode n = gapless n := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  interval_cases n <;> norm_num [twoMode, gapless, nodeMinus, nodePlus] <;> nlinarith

theorem twoMode_nonneg (n : ℕ) : 0 ≤ twoMode n := by
  have h1 := node_bounds.1.le
  have h2 := h1.trans node_bounds.2.1
  unfold twoMode
  positivity

theorem twoMode_contraction (n : ℕ) : twoMode (n + 1) ≤ nodePlus * twoMode n := by
  have h := mul_nonneg (sub_nonneg.mpr node_bounds.2.1)
    (pow_nonneg node_bounds.1.le n)
  simp only [twoMode, pow_succ]
  nlinarith

theorem twoMode_exponential_bound (n : ℕ) : twoMode n ≤ nodePlus ^ n := by
  induction n with
  | zero => norm_num [twoMode]
  | succ n ih =>
      calc
        twoMode (n + 1) ≤ nodePlus * twoMode n := twoMode_contraction n
        _ ≤ nodePlus * nodePlus ^ n := mul_le_mul_of_nonneg_left ih
          (node_bounds.1.le.trans node_bounds.2.1)
        _ = nodePlus ^ (n + 1) := by ring

theorem gapless_positive (n : ℕ) : 0 < gapless n := by
  unfold gapless
  positivity

theorem gapless_le_one (n : ℕ) : gapless n ≤ 1 := by
  unfold gapless
  apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
  linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

theorem gapless_not_summable : ¬ Summable gapless := by
  intro h
  change Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) at h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- There is no exponential upper envelope, with any finite prefactor. -/
theorem gapless_no_exponential_bound :
    ¬ ∃ A q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ, gapless n ≤ A * q ^ n := by
  rintro ⟨A, q, hq0, hq1, hbound⟩
  apply gapless_not_summable
  apply Summable.of_nonneg_of_le (fun n => (gapless_positive n).le) hbound
  exact (summable_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hq0])).mul_left A

/-- An exact finite-data obstruction, rather than a numerical experiment. -/
theorem four_samples_do_not_determine_exponential_decay :
    (∀ n : ℕ, n ≤ 3 → twoMode n = gapless n) ∧
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ, twoMode n ≤ q ^ n) ∧
    (¬ ∃ A q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ, gapless n ≤ A * q ^ n) := by
  refine ⟨four_samples_equal, ?_, gapless_no_exponential_bound⟩
  exact ⟨nodePlus, node_bounds.1.trans_le node_bounds.2.1,
    node_bounds.2.2, twoMode_exponential_bound⟩

/-- Dual polynomial for a support endpoint b. If x ≤ b this is nonnegative. -/
noncomputable def supportPolynomial (b x : ℝ) : ℝ :=
  (b - x) * (x - nodeMinus) ^ 2

theorem support_polynomial_nonneg {b x : ℝ} (hx : x ≤ b) :
    0 ≤ supportPolynomial b x := by
  exact mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)

/-- A four-moment exact dual certificate. The moments are those of uniform
measure on [0,1], and also of the two-point rule above. -/
theorem support_polynomial_sum {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (b : ℝ)
    (h0 : ∑ i ∈ s, w i = 1)
    (h1 : ∑ i ∈ s, w i * x i = 1 / 2)
    (h2 : ∑ i ∈ s, w i * x i ^ 2 = 1 / 3)
    (h3 : ∑ i ∈ s, w i * x i ^ 3 = 1 / 4) :
    (∑ i ∈ s, w i * supportPolynomial b (x i)) = (b - nodePlus) / 6 := by
  have hexpand : (∑ i ∈ s, w i * supportPolynomial b (x i)) =
      b * (∑ i ∈ s, w i * x i ^ 2) - (∑ i ∈ s, w i * x i ^ 3) -
      2 * nodeMinus * b * (∑ i ∈ s, w i * x i) +
      2 * nodeMinus * (∑ i ∈ s, w i * x i ^ 2) +
      nodeMinus ^ 2 * b * (∑ i ∈ s, w i) -
      nodeMinus ^ 2 * (∑ i ∈ s, w i * x i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold supportPolynomial
    ring
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ha : nodeMinus ^ 2 = nodeMinus - 1 / 6 := by
    dsimp [nodeMinus]
    nlinarith
  have hab : nodeMinus + nodePlus = 1 := by
    dsimp [nodeMinus, nodePlus]
    ring
  rw [hexpand, h0, h1, h2, h3, ha]
  nlinarith

/-- Sharp lower bound on the transfer-spectrum endpoint; equivalently an
UPPER bound on the lowest energy, not a proof of a positive mass gap. -/
theorem support_endpoint_lower_bound {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (b : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, x i ≤ b)
    (h0 : ∑ i ∈ s, w i = 1)
    (h1 : ∑ i ∈ s, w i * x i = 1 / 2)
    (h2 : ∑ i ∈ s, w i * x i ^ 2 = 1 / 3)
    (h3 : ∑ i ∈ s, w i * x i ^ 3 = 1 / 4) : nodePlus ≤ b := by
  have hnonneg : 0 ≤ ∑ i ∈ s, w i * supportPolynomial b (x i) :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi)
      (support_polynomial_nonneg (hx i hi)))
  rw [support_polynomial_sum s w x b h0 h1 h2 h3] at hnonneg
  linarith

/-- Adding arbitrarily small spectral weight near zero. -/
noncomputable def contaminated (C : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  (1 - ε) * C n + ε * gapless n

theorem contamination_uniformly_small (C : ℕ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hC : ∀ n, 0 ≤ C n ∧ C n ≤ 1) (n : ℕ) :
    |contaminated C ε n - C n| ≤ ε := by
  have h0 := (gapless_positive n).le
  have h1 := gapless_le_one n
  have hlo := mul_nonneg hε (sub_nonneg.mpr (hC n).2)
  have hhi := mul_nonneg hε (sub_nonneg.mpr h1)
  have hpC := mul_nonneg hε (hC n).1
  have hpG := mul_nonneg hε h0
  rw [abs_le]
  unfold contaminated
  constructor <;> nlinarith

theorem contamination_no_exponential_bound (C : ℕ → ℝ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC : ∀ n, 0 ≤ C n) :
    ¬ ∃ A q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ, contaminated C ε n ≤ A * q ^ n := by
  rintro ⟨A, q, hq0, hq1, hbound⟩
  apply gapless_no_exponential_bound
  refine ⟨A / ε, q, hq0, hq1, ?_⟩
  intro n
  have hbase := mul_nonneg (sub_nonneg.mpr hε1) (hC n)
  have hlow : ε * gapless n ≤ A * q ^ n := by
    have hb := hbound n
    unfold contaminated at hb
    linarith
  have hdiv := (le_div_iff hε0).mpr (by simpa [mul_comm] using hlow)
  convert hdiv using 1
  ring

#print axioms variance_nonneg
#print axioms variance_eq_second_moment
#print axioms zero_variance_forces_supported_mode
#print axioms normalized_balance
#print axioms effective_rate_derivative
#print axioms moment_derivative
#print axioms finite_effective_rate_derivative
#print axioms tilted_weight_normalized
#print axioms tilted_moment
#print axioms finite_rate_derivative_eq_neg_variance
#print axioms node_bounds
#print axioms four_samples_equal
#print axioms twoMode_nonneg
#print axioms twoMode_contraction
#print axioms twoMode_exponential_bound
#print axioms gapless_positive
#print axioms gapless_le_one
#print axioms gapless_not_summable
#print axioms gapless_no_exponential_bound
#print axioms four_samples_do_not_determine_exponential_decay
#print axioms support_polynomial_nonneg
#print axioms support_polynomial_sum
#print axioms support_endpoint_lower_bound
#print axioms contamination_uniformly_small
#print axioms contamination_no_exponential_bound

end SpectralTransfer
````
