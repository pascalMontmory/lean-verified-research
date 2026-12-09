import JanusAudit.StaticEinstein

/-!
Radial geometric sub-obligation of eq-2024-tov-positive.
Source: src-2024-epjc, corpus doc-0771c7ed1ee7, EPJC 84:1226 (2024),
publisher PDF pp.19-20, (110a), (116), (118). PDF SHA256:
40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
The radial Einstein formula is derived here, not printed as such in the paper.
Coordinates (x0,r,theta,phi), signature +---; staticRicciOf fixes the sign.
No field equation, matter tensor, conservation law or TOV identity is assumed.
Centre and polar axes are excluded; no assertion of physical singularity.
-/
set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false
namespace JanusAudit
open Filter Topology

/-- Mixed radial Einstein component from full Ricci and scalar contractions. -/
noncomputable def staticRadialEinsteinOf (nu lam : ℝ → ℝ)
    (conn : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (∑ j : Fin 4, staticInverse (nu (p 1)) (lam (p 1)) (p 1)
    (Real.sin (p 2)) 1 j * staticRicciOf conn p j 1) -
  (∑ i : Fin 4, ∑ j : Fin 4, staticInverse (nu (p 1)) (lam (p 1)) (p 1)
    (Real.sin (p 2)) i j * staticRicciOf conn p i j) / 2

/-- Actual derivatives of the computed connection; no prescribed curvature value. -/
theorem static_radial_einstein_gamma (nu lam : ℝ → ℝ) (p : Fin 4 → ℝ) (n l nn : ℝ)
    (hn : HasDerivAt nu n (p 1)) (hl : HasDerivAt lam l (p 1))
    (hnn : HasDerivAt (deriv nu) nn (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) :
    staticRadialEinsteinOf nu lam (staticGammaField nu lam) p =
      (1 - Real.exp (-lam (p 1))) / (p 1)^2 -
        Real.exp (-lam (p 1)) * n / (p 1) := by
  have h00 := ((hn.exp.mul hnn).div (hl.exp.const_mul 2)
    (mul_ne_zero (by norm_num) (Real.exp_ne_zero _))).deriv
  have hrr := ((hasDerivAt_id (p 1)).neg.div hl.exp (Real.exp_ne_zero _)).deriv
  have hrrs := (((hasDerivAt_id (p 1)).mul_const ((Real.sin (p 2))^2)).neg.div
    hl.exp (Real.exp_ne_zero _)).deriv
  dsimp only [id] at hrr hrrs
  have hcot := ((Real.hasDerivAt_cos (p 2)).div (Real.hasDerivAt_sin (p 2)) hs).deriv
  have hsc := ((Real.hasDerivAt_sin (p 2)).mul (Real.hasDerivAt_cos (p 2))).deriv
  simp [staticRadialEinsteinOf, staticInverse, Matrix.diagonal, staticRicciOf,
    flrwPartial, staticGammaField, staticGamma, Fin.sum_univ_succ, Function.update]
  rw [h00, hnn.deriv, hrr, hrrs, hcot, hsc, hn.deriv, hl.deriv, Real.exp_neg]
  field_simp [hr, hs, Real.exp_ne_zero]
  ring_nf

/-- Radial contraction of the connection differentiated from the metric (110a). -/
theorem static_radial_einstein_from_metric (nu lam : ℝ → ℝ) (J : Set ℝ)
    (hJ : IsOpen J) (p : Fin 4 → ℝ) (hp : p 1 ∈ J)
    (hnC : ContDiffOn ℝ 2 nu J) (hlC : ContDiffOn ℝ 2 lam J)
    (hr : 0 < p 1) (ht : 0 < p 2) (htpi : p 2 < Real.pi) :
    staticRadialEinsteinOf nu lam (staticConnection nu lam) p =
      (1 - Real.exp (-lam (p 1))) / (p 1)^2 -
        Real.exp (-lam (p 1)) * deriv nu (p 1) / (p 1) := by
  have hI : J ∈ 𝓝 (p 1) := hJ.mem_nhds hp
  have hnd : DifferentiableOn ℝ nu J := hnC.differentiableOn (by norm_num)
  have hld : DifferentiableOn ℝ lam J := hlC.differentiableOn (by norm_num)
  have hnnC : ContDiffOn ℝ 1 (deriv nu) J := hnC.deriv_of_isOpen hJ (by norm_num)
  have hnnd : DifferentiableOn ℝ (deriv nu) J := hnnC.differentiableOn (by norm_num)
  have hs : Real.sin (p 2) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht htpi)
  have hreg : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ nu (q 1) ∧
      DifferentiableAt ℝ lam (q 1) ∧ q 1 ≠ 0 ∧ Real.sin (q 2) ≠ 0 := by
    have hnq := (continuous_apply 1).continuousAt.tendsto.eventually
      (hnd.eventually_differentiableAt hI)
    have hlq := (continuous_apply 1).continuousAt.tendsto.eventually
      (hld.eventually_differentiableAt hI)
    have hrq : ∀ᶠ q : Fin 4 → ℝ in 𝓝 p, q 1 ≠ 0 :=
      (continuous_apply 1).continuousAt.eventually_ne (ne_of_gt hr)
    have hsq : ∀ᶠ q : Fin 4 → ℝ in 𝓝 p, Real.sin (q 2) ≠ 0 :=
      (Real.continuous_sin.comp (continuous_apply 2)).continuousAt.eventually_ne hs
    filter_upwards [hnq, hlq, hrq, hsq] with q hn hl hqr hqs
    exact ⟨hn, hl, hqr, hqs⟩
  have he : staticRadialEinsteinOf nu lam (staticConnection nu lam) p =
      staticRadialEinsteinOf nu lam (staticGammaField nu lam) p := by
    simp only [staticRadialEinsteinOf, static_ricci_from_metric_eq nu lam p hreg]
  rw [he]
  exact static_radial_einstein_gamma nu lam p _ _ _
    (hnd.differentiableAt hI).hasDerivAt (hld.differentiableAt hI).hasDerivAt
    (hnnd.differentiableAt hI).hasDerivAt (ne_of_gt hr) hs

/-- The radial formula isolates the lapse gradient. The denominator is positive
inside this real exponential chart, not an extra field or boundary assumption. -/
theorem static_radial_einstein_gradient (nu lam : ℝ → ℝ) (J : Set ℝ)
    (hJ : IsOpen J) (p : Fin 4 → ℝ) (hp : p 1 ∈ J)
    (hnC : ContDiffOn ℝ 2 nu J) (hlC : ContDiffOn ℝ 2 lam J)
    (hr : 0 < p 1) (ht : 0 < p 2) (htpi : p 2 < Real.pi) :
    0 < p 1 - 2 * staticGeometricMass lam (p 1) ∧
    deriv nu (p 1) / 2 =
      (staticGeometricMass lam (p 1) - (p 1)^3 *
        staticRadialEinsteinOf nu lam (staticConnection nu lam) p / 2) /
      ((p 1) * (p 1 - 2 * staticGeometricMass lam (p 1))) := by
  have hd : p 1 - 2 * staticGeometricMass lam (p 1) =
      (p 1) * Real.exp (-lam (p 1)) := by
    dsimp [staticGeometricMass]
    ring
  constructor
  · rw [hd]
    exact mul_pos hr (Real.exp_pos _)
  · rw [static_radial_einstein_from_metric nu lam J hJ p hp hnC hlC hr ht htpi, hd]
    dsimp [staticGeometricMass]
    field_simp [ne_of_gt hr, Real.exp_ne_zero]
    <;> ring

/-- Exact audit family, not a matter solution: lambda=0, nu=a*r+b.
It includes the flat a=0 case and detects confusion with the temporal component. -/
theorem static_radial_einstein_affine_witness (a b : ℝ) (p : Fin 4 → ℝ)
    (hr : 0 < p 1) (ht : 0 < p 2) (htpi : p 2 < Real.pi) :
    staticRadialEinsteinOf (fun r => a * r + b) (fun _ => 0)
      (staticConnection (fun r => a * r + b) (fun _ => 0)) p = -a / (p 1) ∧
    staticEinsteinOf (fun r => a * r + b) (fun _ => 0)
      (staticConnection (fun r => a * r + b) (fun _ => 0)) p = 0 := by
  have hn : ContDiff ℝ 2 (fun r : ℝ => a * r + b) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hd : deriv (fun r : ℝ => a * r + b) (p 1) = a := by
    simpa using (((hasDerivAt_id (p 1)).const_mul a).add_const b).deriv
  constructor
  · rw [static_radial_einstein_from_metric _ _ Set.univ isOpen_univ p
      (Set.mem_univ _) hn.contDiffOn contDiffOn_const hr ht htpi]
    simp [hd, neg_div]
  · rw [static_einstein_from_metric _ _ Set.univ isOpen_univ p
      (Set.mem_univ _) hn.contDiffOn contDiffOn_const hr ht htpi]
    simp

end JanusAudit
