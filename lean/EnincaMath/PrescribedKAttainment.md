# EnincaMath/PrescribedKAttainment — source et preuves en Markdown

[Source Lean](PrescribedKAttainment.lean) · [Formules et portée](../../docs/enincamath.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `5753be08fea7b79a7349b2eb05fbece71ab9bbb1d387ec37119da5b710cbdb27`.
- Déclarations de ce fichier dans le catalogue : **4**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaMath.attainmentF_hasDerivAt`
- `EnincaMath.attainment_interior_saturation`
- `EnincaMath.attainment_criterion_of_interior_saturation`
- `EnincaMath.prescribed_k_necessary_of_F_saturation`

## Portée enregistrée

B1 as used in K2b: derive HasDerivAt F (3\*a\_prime\*R) from ContDiff real 2 a; actual first and second derivatives, fixed real k. No assumed differential identity or physical hypotheses.

K2b only: C2 real a; M,epsilon,h\>0; bounds |a\_prime|\<=M and |R|\<=epsilon on \[0,h\]; endpoint F saturation gives an interior c with both factors saturated. Does not derive endpoint saturation from E or D.

K2c only: C2 real a; c in (0,h); |a\_prime|\<=M on \[0,h\] and both absolute values saturated at c. Fermat with the actual derivative gives a\_second(c)=0, then |M^2+k|=epsilon. No affinity assumption.

Necessity K2b-K2c: for any C2 real a and fixed real k, M,epsilon,h\>0 and segment bounds, |F(h)-F(0)|=3\*M\*epsilon\*h implies |M^2+k|=epsilon. Excludes K2a, K3 and full K1; no physical or empirical conclusion.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
EM-003-ANCHOR-R1.K, K2b–K2c only.
Source: docs/programs/enincamath/EM-003-prescribed-k-attainment-v2.md,
K1a, K2b, K2c; base 42a8237b3aef05cbf8d0fa42a07fb56a9a85dd4a.
Real functions and effective derivatives; no physical hypotheses.
-/
namespace EnincaMath

noncomputable def attainmentF (a : ℝ → ℝ) (k : ℝ) (t : ℝ) : ℝ :=
  3 * a t * ((deriv a t) ^ 2 + k)

noncomputable def attainmentR (a : ℝ → ℝ) (k : ℝ) (t : ℝ) : ℝ :=
  2 * a t * deriv (deriv a) t + (deriv a t) ^ 2 + k

/-- The derivative in K2b is derived from C², not assumed. -/
theorem attainmentF_hasDerivAt (a : ℝ → ℝ) (k : ℝ)
    (ha : ContDiff ℝ 2 a) (t : ℝ) :
    HasDerivAt (attainmentF a k) (3 * deriv a t * attainmentR a k t) t := by
  have ha' : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hp : ContDiff ℝ 1 (deriv a) := (contDiff_succ_iff_deriv.mp ha).2
  have hp' : Differentiable ℝ (deriv a) := hp.differentiable (by norm_num)
  convert ((ha' t).hasDerivAt.const_mul 3).mul
    (((hp' t).hasDerivAt.pow 2).add_const k) using 1
  simp only [attainmentF, attainmentR]
  ring

/-- K2b: an interior point saturates both factors. -/
theorem attainment_interior_saturation (a : ℝ → ℝ) (M ε h k : ℝ)
    (ha : ContDiff ℝ 2 a) (hM : 0 < M) (hε : 0 < ε) (hh : 0 < h)
    (hp : ∀ t ∈ Set.Icc 0 h, |deriv a t| ≤ M)
    (hR : ∀ t ∈ Set.Icc 0 h, |attainmentR a k t| ≤ ε)
    (hsat : |attainmentF a k h - attainmentF a k 0| = 3 * M * ε * h) :
    ∃ c ∈ Set.Ioo 0 h, |deriv a c| = M ∧ |attainmentR a k c| = ε := by
  have hd := attainmentF_hasDerivAt a k ha
  have hcont : Continuous (attainmentF a k) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (attainmentF a k) (fun t => 3 * deriv a t * attainmentR a k t)
    hh hcont.continuousOn (fun t _ => hd t)
  have hprod : |deriv a c| * |attainmentR a k c| = M * ε := by
    have heq : (3 * deriv a c * attainmentR a k c) * h =
        attainmentF a k h - attainmentF a k 0 := by
      apply (eq_div_iff (ne_of_gt hh)).mp
      simpa only [sub_zero] using hslope
    have habs := congrArg abs heq
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      hsat] at habs
    nlinarith
  have hc' : c ∈ Set.Icc 0 h := ⟨hc.1.le, hc.2.le⟩
  have hpc := hp c hc'
  have hrc := hR c hc'
  have hpe : |deriv a c| = M := by
    by_contra hn
    have hlt : |deriv a c| < M := lt_of_le_of_ne hpc hn
    have hle := mul_le_mul_of_nonneg_left hrc (abs_nonneg (deriv a c))
    have hstrict := mul_lt_mul_of_pos_right hlt hε
    nlinarith
  have hre : |attainmentR a k c| = ε := by
    rw [hpe] at hprod
    nlinarith
  exact ⟨c, hc, hpe, hre⟩

/-- K2c at an interior saturated point: Fermat applies to the actual derivative. -/
theorem attainment_criterion_of_interior_saturation (a : ℝ → ℝ) (M ε h k c : ℝ)
    (ha : ContDiff ℝ 2 a)
    (hc : c ∈ Set.Ioo 0 h)
    (hp : ∀ t ∈ Set.Icc 0 h, |deriv a t| ≤ M)
    (hpc : |deriv a c| = M) (hrc : |attainmentR a k c| = ε) :
    |M ^ 2 + k| = ε := by
  have hpreg : ContDiff ℝ 1 (deriv a) := (contDiff_succ_iff_deriv.mp ha).2
  have hpd : HasDerivAt (deriv a) (deriv (deriv a) c) c :=
    (hpreg.differentiable (by norm_num) c).hasDerivAt
  have hzero : deriv (deriv a) c = 0 := by
    rcases le_total 0 (deriv a c) with hpos | hneg
    · have heq : deriv a c = M := by rwa [abs_of_nonneg hpos] at hpc
      have hmax : IsLocalMax (deriv a) c := by
        apply IsMaxOn.isLocalMax (s := Set.Ioo 0 h) _ (Ioo_mem_nhds hc.1 hc.2)
        intro t ht
        rw [heq]
        exact (abs_le.mp (hp t ⟨ht.1.le, ht.2.le⟩)).2
      exact hmax.hasDerivAt_eq_zero hpd
    · have heq : deriv a c = -M := by rw [abs_of_nonpos hneg] at hpc; linarith
      have hmin : IsLocalMin (deriv a) c := by
        apply IsMinOn.isLocalMin (s := Set.Ioo 0 h) _ (Ioo_mem_nhds hc.1 hc.2)
        intro t ht
        rw [heq]
        exact (abs_le.mp (hp t ⟨ht.1.le, ht.2.le⟩)).1
      exact hmin.hasDerivAt_eq_zero hpd
  have hsq : (deriv a c) ^ 2 = M ^ 2 := by
    rw [← hpc, sq_abs]
  simpa only [attainmentR, hzero, mul_zero, zero_add, hsq] using hrc

/-- Necessity K2b–K2c. Does not assume affinity, the criterion, or K2a. -/
theorem prescribed_k_necessary_of_F_saturation (a : ℝ → ℝ) (M ε h k : ℝ)
    (ha : ContDiff ℝ 2 a) (hM : 0 < M) (hε : 0 < ε) (hh : 0 < h)
    (hp : ∀ t ∈ Set.Icc 0 h, |deriv a t| ≤ M)
    (hR : ∀ t ∈ Set.Icc 0 h, |attainmentR a k t| ≤ ε)
    (hsat : |attainmentF a k h - attainmentF a k 0| = 3 * M * ε * h) :
    |M ^ 2 + k| = ε := by
  obtain ⟨c, hc, hpc, hrc⟩ := attainment_interior_saturation a M ε h k ha hM hε hh hp hR hsat
  exact attainment_criterion_of_interior_saturation a M ε h k c ha hc hp hpc hrc

end EnincaMath
````
