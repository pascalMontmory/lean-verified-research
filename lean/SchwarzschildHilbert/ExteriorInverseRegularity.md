# SchwarzschildHilbert/ExteriorInverseRegularity — source et preuves en Markdown

[Source Lean](ExteriorInverseRegularity.lean) · [Formules et portée](../../docs/schwarzschild-hilbert.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `b9b8690305b9f66cc49dd229aed6ae0059ace9d28df562d7bf2b8f75b1dadb73`.
- Déclarations de ce fichier dans le catalogue : **10**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `SchwarzschildHilbert.exteriorInverse_domain_conditions`
- `SchwarzschildHilbert.contDiffOn_exteriorInversePlus`
- `SchwarzschildHilbert.contDiffOn_exteriorInverseMinus`
- `SchwarzschildHilbert.exteriorInversePlus_hasDerivAt`
- `SchwarzschildHilbert.exteriorInverseMinus_hasDerivAt`
- `SchwarzschildHilbert.exteriorInversePlus_tanh`
- `SchwarzschildHilbert.exteriorInverseMinus_tanh`
- `SchwarzschildHilbert.exteriorInversePlus_derivative_eq_reciprocal`
- `SchwarzschildHilbert.exteriorInverseMinus_derivative_eq_reciprocal`
- `SchwarzschildHilbert.exteriorInverse_derivative_signs`

## Portée enregistrée

R\>0,r\>R; for q=exp(r/R-1), s=sqrt(q^2-1), derive q\>1, q^2-1\>0, s\>0 and q+s\>0. Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

For fixed real R\>0, ContDiffOn real infinity (exteriorInversePlus R) (Ioi R); no regularity premise. Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

For fixed real R\>0, ContDiffOn real infinity (exteriorInverseMinus R) (Ioi R); no regularity premise. Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

R\>0,r\>R; HasDerivAt (exteriorInversePlus R) (q/(R\*s)) r; q=exp(r/R-1), s=sqrt(q^2-1). Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

R\>0,r\>R; HasDerivAt (exteriorInverseMinus R) (-q/(R\*s)) r; q=exp(r/R-1), s=sqrt(q^2-1). Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

R\>0,r\>R; tanh(exteriorInversePlus R r)=s/q, derived from the established cosh logarithmic inverse and sinh positivity. Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

R\>0,r\>R; tanh(exteriorInverseMinus R r)=-s/q by the defined negative branch. Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

R\>0,r\>R; q/(R\*s)=1/(R\*tanh(exteriorInversePlus R r)). Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

R\>0,r\>R; -q/(R\*s)=1/(R\*tanh(exteriorInverseMinus R r)). Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

R\>0,r\>R; q/(R\*s)\>0 and -q/(R\*s)\<0; R\*s and R\*tanh(Iplus(r)), R\*tanh(Iminus(r)) are nonzero. Both derivative coefficients are explicitly proved nonzero from their strict signs. Scalar exterior result only; no horizon, 4D inverse differential or physical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import SchwarzschildHilbert.ExteriorPullback
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Petit--D'Agostini, MPLA 30(9), 1550051 (2015), author copy, registry v2.
PDF p.3, equation (10), SHA256
e6b6ba9d9347fc704a34e652a32377725e15a919d8430bc8013fe6a38c5ad7bb.
Audit-derived statement C1d in
reports/research/schwarzschild-hilbert/20261128-charts-pullback-feca4b5/NOTE.md v2.
Only scalar inverse regularity on r>R>0 is proved. R is constant.
No smoothness at r=R, inverse 4D differential, metric raccord, or physical claim.
The inverse definitions and previously proved branch identities are unchanged.
-/

namespace SchwarzschildHilbert

/-- All analytic domain conditions follow from the strict exterior hypotheses. -/
theorem exteriorInverse_domain_conditions (R r : ℝ) (hR : 0 < R) (hr : R < r) :
    let q := Real.exp (r / R - 1)
    let s := Real.sqrt (q ^ 2 - 1)
    1 < q ∧ 0 < q ^ 2 - 1 ∧ 0 < s ∧ 0 < q + s := by
  dsimp
  have hu : 0 < r / R - 1 := by
    have : 1 < r / R := (lt_div_iff hR).mpr (by simpa using hr)
    linarith
  have hq := Real.one_lt_exp_iff.mpr hu
  have hd : 0 < Real.exp (r / R - 1) ^ 2 - 1 := by nlinarith
  have hs := Real.sqrt_pos.2 hd
  exact ⟨hq, hd, hs, by linarith⟩

theorem contDiffOn_exteriorInversePlus (R : ℝ) (hR : 0 < R) :
    ContDiffOn ℝ ⊤ (exteriorInversePlus R) (Set.Ioi R) := by
  have hq : ContDiffOn ℝ ⊤ (fun r : ℝ => Real.exp (r / R - 1)) (Set.Ioi R) :=
    ((contDiff_id.div_const R).sub contDiff_const).exp.contDiffOn
  have hs := (hq.pow 2 |>.sub contDiffOn_const).sqrt
    (fun r hr => ne_of_gt (exteriorInverse_domain_conditions R r hR hr).2.1)
  exact (hq.add hs).log
    (fun r hr => ne_of_gt (exteriorInverse_domain_conditions R r hR hr).2.2.2)

theorem contDiffOn_exteriorInverseMinus (R : ℝ) (hR : 0 < R) :
    ContDiffOn ℝ ⊤ (exteriorInverseMinus R) (Set.Ioi R) :=
  (contDiffOn_exteriorInversePlus R hR).neg

theorem exteriorInversePlus_hasDerivAt (R r : ℝ) (hR : 0 < R) (hr : R < r) :
    HasDerivAt (exteriorInversePlus R)
      (Real.exp (r / R - 1) / (R * Real.sqrt (Real.exp (r / R - 1) ^ 2 - 1))) r := by
  obtain ⟨hq, hd, hs, hp⟩ := exteriorInverse_domain_conditions R r hR hr
  have he := (((hasDerivAt_id r).div_const R).sub_const 1).exp
  have hroot := ((he.pow 2).sub_const 1).sqrt (ne_of_gt hd)
  have hlog := (he.add hroot).log (ne_of_gt hp)
  convert hlog using 1
  dsimp
  generalize Real.exp (r / R - 1) = q at *
  generalize Real.sqrt (q ^ 2 - 1) = s at *
  field_simp [ne_of_gt hR, ne_of_gt hs, ne_of_gt hp]
  ring

theorem exteriorInverseMinus_hasDerivAt (R r : ℝ) (hR : 0 < R) (hr : R < r) :
    HasDerivAt (exteriorInverseMinus R)
      (-Real.exp (r / R - 1) / (R * Real.sqrt (Real.exp (r / R - 1) ^ 2 - 1))) r := by
  simpa only [neg_div] using (exteriorInversePlus_hasDerivAt R r hR hr).neg

/-- The hyperbolic coefficient is derived from the established logarithmic inverse. -/
theorem exteriorInversePlus_tanh (R r : ℝ) (hR : 0 < R) (hr : R < r) :
    Real.tanh (exteriorInversePlus R r) =
      Real.sqrt (Real.exp (r / R - 1) ^ 2 - 1) / Real.exp (r / R - 1) := by
  obtain ⟨hq, hd, hs, _⟩ := exteriorInverse_domain_conditions R r hR hr
  obtain ⟨ha, hc⟩ := cosh_log_sqrt_inverse _ hq
  change 0 < exteriorInversePlus R r at ha
  change Real.cosh (exteriorInversePlus R r) = Real.exp (r / R - 1) at hc
  have hsp : 0 < Real.sinh (exteriorInversePlus R r) := Real.sinh_pos_iff.mpr ha
  have hsq := Real.sinh_sq (exteriorInversePlus R r)
  rw [hc] at hsq
  have hsroot := Real.sq_sqrt (le_of_lt hd)
  have heq : Real.sinh (exteriorInversePlus R r) =
      Real.sqrt (Real.exp (r / R - 1) ^ 2 - 1) := by nlinarith
  rw [Real.tanh_eq_sinh_div_cosh, hc, heq]

theorem exteriorInverseMinus_tanh (R r : ℝ) (hR : 0 < R) (hr : R < r) :
    Real.tanh (exteriorInverseMinus R r) =
      -Real.sqrt (Real.exp (r / R - 1) ^ 2 - 1) / Real.exp (r / R - 1) := by
  rw [exteriorInverseMinus, Real.tanh_neg, exteriorInversePlus_tanh R r hR hr, neg_div]

theorem exteriorInversePlus_derivative_eq_reciprocal
    (R r : ℝ) (hR : 0 < R) (hr : R < r) :
    Real.exp (r / R - 1) / (R * Real.sqrt (Real.exp (r / R - 1) ^ 2 - 1)) =
      1 / (R * Real.tanh (exteriorInversePlus R r)) := by
  rw [exteriorInversePlus_tanh R r hR hr]
  field_simp

theorem exteriorInverseMinus_derivative_eq_reciprocal
    (R r : ℝ) (hR : 0 < R) (hr : R < r) :
    -Real.exp (r / R - 1) / (R * Real.sqrt (Real.exp (r / R - 1) ^ 2 - 1)) =
      1 / (R * Real.tanh (exteriorInverseMinus R r)) := by
  rw [exteriorInverseMinus, Real.tanh_neg, mul_neg, one_div_neg_eq_neg_one_div, neg_div,
    exteriorInversePlus_derivative_eq_reciprocal R r hR hr]

/-- Opposite derivative signs and nonzero denominators; no extra premises. -/
theorem exteriorInverse_derivative_signs (R r : ℝ) (hR : 0 < R) (hr : R < r) :
    let q := Real.exp (r / R - 1)
    let s := Real.sqrt (q ^ 2 - 1)
    0 < q / (R * s) ∧ -q / (R * s) < 0 ∧
      q / (R * s) ≠ 0 ∧ -q / (R * s) ≠ 0 ∧ R * s ≠ 0 ∧ R * Real.tanh (exteriorInversePlus R r) ≠ 0 ∧
      R * Real.tanh (exteriorInverseMinus R r) ≠ 0 := by
  obtain ⟨_, _, hs, _⟩ := exteriorInverse_domain_conditions R r hR hr
  dsimp
  have hq0 := Real.exp_pos (r / R - 1)
  have hden := mul_pos hR hs
  have hplus := div_pos hq0 hden
  have hminus := div_neg_of_neg_of_pos (neg_neg_of_pos hq0) hden
  refine ⟨hplus, hminus, ne_of_gt hplus, ne_of_lt hminus, ne_of_gt hden, ?_, ?_⟩
  · rw [exteriorInversePlus_tanh R r hR hr]
    exact mul_ne_zero (ne_of_gt hR) (div_ne_zero (ne_of_gt hs) (ne_of_gt hq0))
  · rw [exteriorInverseMinus_tanh R r hR hr]
    exact mul_ne_zero (ne_of_gt hR)
      (div_ne_zero (neg_ne_zero.mpr (ne_of_gt hs)) (ne_of_gt hq0))

end SchwarzschildHilbert
````
