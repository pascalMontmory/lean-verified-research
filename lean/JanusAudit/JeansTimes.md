# JanusAudit/JeansTimes — source et preuves en Markdown

[Source Lean](JeansTimes.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `10cdd58a2c366489c2d5fc022d51994fc85ac0184cabdeea090458d792a9379c`.
- Déclarations de ce fichier dans le catalogue : **7**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `JanusAudit.jeansTime_pos`
- `JanusAudit.jeansTime_ratio`
- `JanusAudit.jeansTime_le_factor_iff`
- `JanusAudit.jeansTime_lt_iff`
- `JanusAudit.jeansTime_le_tenth_iff`
- `JanusAudit.jeansTime_strict_order_not_tenth`
- `JanusAudit.jeansTime_of_nonpos_product`

## Portée enregistrée

Positivity of the printed time expression for G\>0 and rho\>0. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation. Candidate pending fresh common compilation and two independent final reviews.

Exact ratio t(G,sigma)/t(G,rho)=sqrt(rho/sigma) for G,rho,sigma\>0; sigma represents abs(rhoBar). No density ordering assumed. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation. Candidate pending fresh common compilation and two independent final reviews.

Sharp quantitative criterion t(G,sigma)\<=epsilon\*t(G,rho) iff rho\<=epsilon^2\*sigma for G,rho,sigma\>0 and epsilon\>=0. A small epsilon requires its explicit density condition; not inferred from rho\<sigma. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation. Candidate pending fresh common compilation and two independent final reviews.

Strict order reversal t(G,sigma)\<t(G,rho) iff rho\<sigma for G,rho,sigma\>0. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation. Candidate pending fresh common compilation and two independent final reviews.

Factor-ten criterion t(G,sigma)\<=t(G,rho)/10 iff 100\*rho\<=sigma for G,rho,sigma\>0. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation. Candidate pending fresh common compilation and two independent final reviews.

Exact counterexample G=1,rho=1,sigma=4: the barred time is strictly shorter but is not at most one tenth of the other time. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation. Candidate pending fresh common compilation and two independent final reviews.

Totalized real expression equals zero when G\*rho\<=0, including G=0 or rho=0. This is not a physical limit or a divergence theorem. Scalar algebra of (107) only; no dispersion derivation, nonlinear formation, common physical clock identification or empirical validation. Candidate pending fresh common compilation and two independent final reviews.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Source: src-2024-epjc, Petit--Margnat--Zejli, EPJC 84:1226 (2024),
DOI 10.1140/epjc/s10052-024-13569-w, PDF/printed p.17, (107), unique occurrence.
PDF SHA256: 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
The printed barred density occurs inside absolute value: sigma = |rhoBar|.
Pages 17 and 18 visually checked; the nonlinear narrative on p.18 is excluded.
The undefined qualitative comparison is replaced by an explicit epsilon bound.
These are real scalar identities for the printed time definition, not a
derivation from coupled field equations or a physical instability theorem.
-/

namespace JanusAudit

/-- The time expression in (107); physical use requires G > 0 and rho > 0. -/
noncomputable def jeansTime (G rho : ℝ) : ℝ :=
  1 / Real.sqrt (4 * Real.pi * G * rho)

theorem jeansTime_pos (G rho : ℝ) (hG : 0 < G) (hrho : 0 < rho) :
    0 < jeansTime G rho := by
  unfold jeansTime
  positivity

/-- Exact ratio; sigma represents the magnitude of the barred density. -/
theorem jeansTime_ratio (G rho sigma : ℝ) (hG : 0 < G)
    (hrho : 0 < rho) (hsigma : 0 < sigma) :
    jeansTime G sigma / jeansTime G rho = Real.sqrt (rho / sigma) := by
  unfold jeansTime
  simp only [one_div, div_inv_eq_mul]
  rw [mul_comm, ← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp
  ring

/-- Sharp quantitative replacement of the printed qualitative comparison. -/
theorem jeansTime_le_factor_iff (G rho sigma epsilon : ℝ) (hG : 0 < G)
    (hrho : 0 < rho) (hsigma : 0 < sigma) (hepsilon : 0 ≤ epsilon) :
    jeansTime G sigma ≤ epsilon * jeansTime G rho ↔
      rho ≤ epsilon ^ 2 * sigma := by
  rw [← div_le_iff (jeansTime_pos G rho hG hrho),
    jeansTime_ratio G rho sigma hG hrho hsigma,
    Real.sqrt_le_left hepsilon, div_le_iff hsigma]

theorem jeansTime_lt_iff (G rho sigma : ℝ) (hG : 0 < G)
    (hrho : 0 < rho) (hsigma : 0 < sigma) :
    jeansTime G sigma < jeansTime G rho ↔ rho < sigma := by
  have h := jeansTime_pos G rho hG hrho
  rw [← div_lt_one h, jeansTime_ratio G rho sigma hG hrho hsigma,
    Real.sqrt_lt (by positivity) (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num [div_lt_iff hsigma]

/-- A factor ten in time is equivalent to a factor one hundred in density. -/
theorem jeansTime_le_tenth_iff (G rho sigma : ℝ) (hG : 0 < G)
    (hrho : 0 < rho) (hsigma : 0 < sigma) :
    jeansTime G sigma ≤ jeansTime G rho / 10 ↔ 100 * rho ≤ sigma := by
  have h := jeansTime_le_factor_iff G rho sigma (1 / 10) hG hrho hsigma (by norm_num)
  norm_num at h
  constructor
  · intro ht
    have hd := h.mp (by nlinarith)
    nlinarith
  · intro hd
    have ht := h.mpr (by nlinarith)
    nlinarith

/-- Strict density ordering alone does not give a factor ten in time. -/
theorem jeansTime_strict_order_not_tenth :
    jeansTime 1 4 < jeansTime 1 1 ∧
      ¬ jeansTime 1 4 ≤ jeansTime 1 1 / 10 := by
  constructor
  · exact (jeansTime_lt_iff 1 1 4 (by norm_num) (by norm_num) (by norm_num)).2
      (by norm_num)
  · rw [jeansTime_le_tenth_iff 1 1 4 (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- Lean's totalized value outside the positive-product domain, not a limit. -/
theorem jeansTime_of_nonpos_product (G rho : ℝ) (h : G * rho ≤ 0) :
    jeansTime G rho = 0 := by
  have hp : 4 * Real.pi * G * rho ≤ 0 := by
    nlinarith [Real.pi_pos, mul_nonpos_of_nonneg_of_nonpos (le_of_lt Real.pi_pos) h]
  simp [jeansTime, Real.sqrt_eq_zero_of_nonpos hp]

end JanusAudit
````
