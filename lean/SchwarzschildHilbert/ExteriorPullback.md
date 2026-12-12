# SchwarzschildHilbert/ExteriorPullback — source et preuves en Markdown

[Source Lean](ExteriorPullback.lean) · [Formules et portée](../../docs/schwarzschild-hilbert.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `4903cf8999bda78ccf87c8d3a1f49f8c20954af15f1b37d35d805cc6c9071946`.
- Déclarations de ce fichier dans le catalogue : **16**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `SchwarzschildHilbert.exteriorRadius_hasDerivAt`
- `SchwarzschildHilbert.exteriorRadius_domain`
- `SchwarzschildHilbert.cosh_log_sqrt_inverse`
- `SchwarzschildHilbert.exteriorInversePlus_domain_right`
- `SchwarzschildHilbert.exteriorInversePlus_left`
- `SchwarzschildHilbert.exteriorInverseMinus_domain_right`
- `SchwarzschildHilbert.exteriorInverseMinus_left`
- `SchwarzschildHilbert.exteriorPhi_hasFDerivAt`
- `SchwarzschildHilbert.exteriorPhiDerivative_matrix`
- `SchwarzschildHilbert.exteriorChartDomain_isOpen`
- `SchwarzschildHilbert.exteriorPhi_maps_domain`
- `SchwarzschildHilbert.exteriorPhi_right_inverse`
- `SchwarzschildHilbert.exteriorPhi_left_inverse`
- `SchwarzschildHilbert.exteriorPsi_maps_domain`
- `SchwarzschildHilbert.exterior_lapse`
- `SchwarzschildHilbert.exterior_pullback_eq16`

## Portée enregistrée

For all real R,rho, HasDerivAt F (R\*tanh rho) rho. Archived radial argument integrated; no claim of novelty.

R\>0 and rho!=0 imply F(rho)\>R and R\*tanh rho!=0. Archived radial argument integrated.

For q\>1, a=log(q+sqrt(q^2-1))\>0 and cosh(a)=q. Auxiliary real inverse identity, no physical content.

R\>0,r\>R: explicit positive logarithmic inverse lies in (0,infinity), and F(inverse)=r.

R\>0,rho\>0: positive inverse composed with F equals rho.

R\>0,r\>R: negative logarithmic inverse lies in (-infinity,0), and F(inverse)=r.

R\>0,rho\<0: negative inverse composed with F equals rho.

Actual Frechet derivative of Phi on Fin 4 -\> Real, ordered (t,rho,theta,phi), for all R and points. Continuous linear map defined by projections and radial factor R\*tanh rho.

The proved Frechet derivative acts on every vector as J.mulVec with J=diag(1,R\*tanh rho,1,1).

Open time set T and radial set D give open coordinate domain T x D x (0,pi) x (phi0,phi0+2pi); nonemptiness is not assumed or asserted.

R\>0; Phi maps the punctured radial chart with preserved time and angular cuts into the exterior chart r\>R.

R\>0,r\>R; Phi(Psi(x))=x for either chosen sign of the radial inverse. Time and angles preserved.

R\>0; Psi(Phi(x))=x on the strictly positive or strictly negative radial half-axis selected by a Boolean.

R\>0; Psi maps the exterior chart r\>R into the chosen positive/negative radial chart, preserving time and angular intervals.

For R\>0, all real rho, 1-R/F(rho)=L/(1+L), L=log(cosh rho).

For R\>0,rho!=0, all real c,theta, full matrix identity J^T G1(F(rho),theta) J=eq16Extended R c rho theta. Uses the proved derivative and the existing eq16\_punctured\_match; no equality premise. Physical chart further restricts c\>0 and 0\<theta\<pi. No assertion at rho=0, curvature, vacuum equations, global extension or empirical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import SchwarzschildHilbert.TimePreserved

/-!
Petit--D'Agostini, MPLA 30(9), 1550051 (2015), author copy, registry v2.
PDF pp.1,3,7: (1), (10), (16); SHA256
e6b6ba9d9347fc704a34e652a32377725e15a919d8430bc8013fe6a38c5ad7bb.
Audit derivation: 20261128-charts-pullback-feca4b5/NOTE.md v2, C1--C2.
The printed reference to (2) before (16) is retained as a source discrepancy.
Coordinates (t,rho,theta,phi); R>0; no physical or Janus assumptions imported.
Only exterior branch identities and a coefficient pullback are asserted.
-/

namespace SchwarzschildHilbert

noncomputable def exteriorRadius (R rho : ℝ) : ℝ :=
  R * (1 + Real.log (Real.cosh rho))

noncomputable def exteriorInversePlus (R r : ℝ) : ℝ :=
  Real.log (Real.exp (r / R - 1) + Real.sqrt (Real.exp (r / R - 1) ^ 2 - 1))

noncomputable def exteriorInverseMinus (R r : ℝ) : ℝ := -exteriorInversePlus R r

/-- Archived radial argument, now checked in the programme module. -/
theorem exteriorRadius_hasDerivAt (R rho : ℝ) :
    HasDerivAt (exteriorRadius R) (R * Real.tanh rho) rho := by
  have h := (Real.hasDerivAt_log (ne_of_gt (Real.cosh_pos rho))).comp rho
    (Real.hasDerivAt_cosh rho)
  simpa only [exteriorRadius, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv, mul_comm] using
    (h.const_add 1).const_mul R

theorem exteriorRadius_domain (R rho : ℝ) (hR : 0 < R) (hrho : rho ≠ 0) :
    R < exteriorRadius R rho ∧ R * Real.tanh rho ≠ 0 := by
  have hL := Real.log_pos (Real.one_lt_cosh.mpr hrho)
  constructor
  · unfold exteriorRadius
    nlinarith
  · apply mul_ne_zero (ne_of_gt hR)
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.mpr hrho) (ne_of_gt (Real.cosh_pos rho))

/-- Auxiliary logarithmic inverse; all square roots are on their genuine domain. -/
theorem cosh_log_sqrt_inverse (q : ℝ) (hq : 1 < q) :
    0 < Real.log (q + Real.sqrt (q ^ 2 - 1)) ∧
      Real.cosh (Real.log (q + Real.sqrt (q ^ 2 - 1))) = q := by
  have hs := Real.sqrt_nonneg (q ^ 2 - 1)
  have hsq : Real.sqrt (q ^ 2 - 1) ^ 2 = q ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  have hp : 0 < q + Real.sqrt (q ^ 2 - 1) := by linarith
  have hi : (q + Real.sqrt (q ^ 2 - 1))⁻¹ = q - Real.sqrt (q ^ 2 - 1) := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  constructor
  · exact Real.log_pos (by linarith)
  · rw [Real.cosh_eq, Real.exp_log hp, Real.exp_neg, Real.exp_log hp, hi]
    ring

theorem exteriorInversePlus_domain_right (R r : ℝ) (hR : 0 < R) (hr : R < r) :
    0 < exteriorInversePlus R r ∧ exteriorRadius R (exteriorInversePlus R r) = r := by
  have hu : 0 < r / R - 1 := by
    have : 1 < r / R := (lt_div_iff hR).mpr (by simpa using hr)
    linarith
  have hq : 1 < Real.exp (r / R - 1) := Real.one_lt_exp_iff.mpr hu
  obtain ⟨hp, hc⟩ := cosh_log_sqrt_inverse _ hq
  refine ⟨hp, ?_⟩
  unfold exteriorRadius exteriorInversePlus
  rw [hc, Real.log_exp]
  field_simp

theorem exteriorInversePlus_left (R rho : ℝ) (hR : 0 < R) (hrho : 0 < rho) :
    exteriorInversePlus R (exteriorRadius R rho) = rho := by
  have hd := exteriorRadius_domain R rho hR (ne_of_gt hrho)
  obtain ⟨hp, hright⟩ := exteriorInversePlus_domain_right R _ hR hd.1
  apply Real.cosh_strictMonoOn.injOn (le_of_lt hp) (le_of_lt hrho)
  have hl : Real.log (Real.cosh (exteriorInversePlus R (exteriorRadius R rho))) =
      Real.log (Real.cosh rho) := by
    change R * (1 + Real.log (Real.cosh
      (exteriorInversePlus R (exteriorRadius R rho)))) =
      R * (1 + Real.log (Real.cosh rho)) at hright
    nlinarith
  have he := congrArg Real.exp hl
  simpa only [Real.exp_log (Real.cosh_pos _)] using he

theorem exteriorInverseMinus_domain_right (R r : ℝ) (hR : 0 < R) (hr : R < r) :
    exteriorInverseMinus R r < 0 ∧ exteriorRadius R (exteriorInverseMinus R r) = r := by
  obtain ⟨hp, he⟩ := exteriorInversePlus_domain_right R r hR hr
  constructor
  · exact neg_neg_of_pos hp
  · simpa only [exteriorInverseMinus, exteriorRadius, Real.cosh_neg] using he

theorem exteriorInverseMinus_left (R rho : ℝ) (hR : 0 < R) (hrho : rho < 0) :
    exteriorInverseMinus R (exteriorRadius R rho) = rho := by
  have h := exteriorInversePlus_left R (-rho) hR (neg_pos.mpr hrho)
  simp only [exteriorRadius, Real.cosh_neg] at h
  unfold exteriorInverseMinus exteriorRadius
  rw [h, neg_neg]

noncomputable def exteriorPhi (R : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => if i = 1 then exteriorRadius R (x 1) else x i

noncomputable def exteriorPhiDerivative (R rho : ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi (fun i => if i = 1 then
    (R * Real.tanh rho) • ContinuousLinearMap.proj (1 : Fin 4)
    else ContinuousLinearMap.proj i)

noncomputable def exteriorJacobian (R rho : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, R * Real.tanh rho, 1, 1]

theorem exteriorPhi_hasFDerivAt (R : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (exteriorPhi R) (exteriorPhiDerivative R (x 1)) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  by_cases hi : i = 1
  · subst i
    simpa only [exteriorPhi, if_pos rfl] using
      (exteriorRadius_hasDerivAt R (x 1)).comp_hasFDerivAt x (hasFDerivAt_apply 1 x)
  · simpa only [exteriorPhi, if_neg hi] using hasFDerivAt_apply i x

theorem exteriorPhiDerivative_matrix (R rho : ℝ) (v : Fin 4 → ℝ) :
    exteriorPhiDerivative R rho v = (exteriorJacobian R rho).mulVec v := by
  funext i
  fin_cases i <;> simp [exteriorPhiDerivative, exteriorJacobian, Matrix.mulVec_diagonal]

/-- Transcription of (1), only used at r>R in the exterior comparison. -/
noncomputable def exteriorMetric (R c r theta : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![c ^ 2 * (1 - R / r), -(1 - R / r)⁻¹,
    -(r ^ 2), -(r ^ 2) * Real.sin theta ^ 2]

/-- Audit coordinate domain; endpoints of the angular cut are not identified. -/
def exteriorChartDomain (T D : Set ℝ) (phi0 : ℝ) : Set (Fin 4 → ℝ) :=
  {x | x 0 ∈ T ∧ x 1 ∈ D ∧ x 2 ∈ Set.Ioo 0 Real.pi ∧
    x 3 ∈ Set.Ioo phi0 (phi0 + 2 * Real.pi)}

theorem exteriorChartDomain_isOpen (T D : Set ℝ) (phi0 : ℝ)
    (hT : IsOpen T) (hD : IsOpen D) : IsOpen (exteriorChartDomain T D phi0) := by
  exact (hT.preimage (continuous_apply 0)).inter
    ((hD.preimage (continuous_apply 1)).inter
      ((isOpen_Ioo.preimage (continuous_apply 2)).inter
        (isOpen_Ioo.preimage (continuous_apply 3))))

theorem exteriorPhi_maps_domain (R phi0 : ℝ) (T : Set ℝ) (hR : 0 < R)
    (x : Fin 4 → ℝ) (hx : x ∈ exteriorChartDomain T ({0}ᶜ) phi0) :
    exteriorPhi R x ∈ exteriorChartDomain T (Set.Ioi R) phi0 := by
  obtain ⟨ht, hr, htheta, hphi⟩ := hx
  have he := (exteriorRadius_domain R (x 1) hR hr).1
  exact ⟨by simpa [exteriorPhi] using ht, by simpa [exteriorPhi] using he,
    by simpa [exteriorPhi] using htheta, by simpa [exteriorPhi] using hphi⟩

noncomputable def exteriorPsi (positive : Bool) (R : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => if i = 1 then
    (if positive then exteriorInversePlus R (x 1) else exteriorInverseMinus R (x 1))
    else x i

theorem exteriorPhi_right_inverse (positive : Bool) (R : ℝ) (hR : 0 < R)
    (x : Fin 4 → ℝ) (hx : R < x 1) :
    exteriorPhi R (exteriorPsi positive R x) = x := by
  funext i
  by_cases hi : i = 1
  · subst i
    cases positive
    · simpa [exteriorPhi, exteriorPsi] using
        (exteriorInverseMinus_domain_right R (x 1) hR hx).2
    · simpa [exteriorPhi, exteriorPsi] using
        (exteriorInversePlus_domain_right R (x 1) hR hx).2
  · simp [exteriorPhi, exteriorPsi, hi]

theorem exteriorPhi_left_inverse (positive : Bool) (R : ℝ) (hR : 0 < R)
    (x : Fin 4 → ℝ) (hx : if positive then 0 < x 1 else x 1 < 0) :
    exteriorPsi positive R (exteriorPhi R x) = x := by
  funext i
  by_cases hi : i = 1
  · subst i
    cases positive
    · simpa [exteriorPhi, exteriorPsi] using exteriorInverseMinus_left R (x 1) hR hx
    · simpa [exteriorPhi, exteriorPsi] using exteriorInversePlus_left R (x 1) hR hx
  · simp [exteriorPhi, exteriorPsi, hi]

theorem exteriorPsi_maps_domain (positive : Bool) (R phi0 : ℝ) (T : Set ℝ)
    (hR : 0 < R) (x : Fin 4 → ℝ)
    (hx : x ∈ exteriorChartDomain T (Set.Ioi R) phi0) :
    exteriorPsi positive R x ∈ exteriorChartDomain T
      (if positive then Set.Ioi 0 else Set.Iio 0) phi0 := by
  obtain ⟨ht, hr, htheta, hphi⟩ := hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [exteriorPsi] using ht
  · cases positive
    · simpa [exteriorPsi] using (exteriorInverseMinus_domain_right R (x 1) hR hr).1
    · simpa [exteriorPsi] using (exteriorInversePlus_domain_right R (x 1) hR hr).1
  · simpa [exteriorPsi] using htheta
  · simpa [exteriorPsi] using hphi

theorem exterior_lapse (R rho : ℝ) (hR : 0 < R) :
    1 - R / exteriorRadius R rho =
      Real.log (Real.cosh rho) / (1 + Real.log (Real.cosh rho)) := by
  have hL := Real.log_nonneg (Real.one_le_cosh rho)
  have hD : 1 + Real.log (Real.cosh rho) ≠ 0 := by linarith
  unfold exteriorRadius
  field_simp [ne_of_gt hR, hD]
  ring

/-- Full 4x4 equality: no desired metric equality occurs among the premises. -/
theorem exterior_pullback_eq16 (R c rho theta : ℝ) (hR : 0 < R) (hrho : rho ≠ 0) :
    (exteriorJacobian R rho).transpose *
      exteriorMetric R c (exteriorRadius R rho) theta * exteriorJacobian R rho =
        eq16Extended R c rho theta := by
  rw [eq16_punctured_match R c rho theta hrho]
  unfold exteriorJacobian exteriorMetric eq16Printed
  rw [exterior_lapse R rho hR, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num [eq16Time, eq16Angular, exteriorRadius, div_eq_mul_inv]
  <;> ring_nf
  simp

end SchwarzschildHilbert
````
