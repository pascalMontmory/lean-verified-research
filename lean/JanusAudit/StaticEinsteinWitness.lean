import JanusAudit.StaticEinstein

/-!
Exact audit witness for the derivation from EPJC 84:1226 (2024), p.19 (110a),
p.20 (116). This specialization is not printed in the publication and is not
claimed to solve its matter equations. Constant nu=log 4 and lambda=log 2
distinguish Ricci00, mixed Einstein00, and its covariant temporal component.
The actual metric connection and the declared Ricci convention are retained.
-/
namespace JanusAudit
open Filter Topology

theorem static_einstein_constant_witness (p : Fin 4 → ℝ)
    (hr : 0 < p 1) (ht : 0 < p 2) (htpi : p 2 < Real.pi) :
    staticRicciOf (staticConnection (fun _ => Real.log 4) (fun _ => Real.log 2)) p 0 0 = 0 ∧
    staticEinsteinOf (fun _ => Real.log 4) (fun _ => Real.log 2)
      (staticConnection (fun _ => Real.log 4) (fun _ => Real.log 2)) p = 1 / (2 * (p 1)^2) ∧
    Real.exp (Real.log 4) * staticEinsteinOf (fun _ => Real.log 4) (fun _ => Real.log 2)
      (staticConnection (fun _ => Real.log 4) (fun _ => Real.log 2)) p = 2 / (p 1)^2 ∧
    staticGeometricMass (fun _ => Real.log 2) (p 1) = p 1 / 4 := by
  have hs : Real.sin (p 2) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht htpi)
  have hreg : ∀ᶠ q : Fin 4 → ℝ in 𝓝 p,
      DifferentiableAt ℝ (fun _ : ℝ => Real.log 4) (q 1) ∧
      DifferentiableAt ℝ (fun _ : ℝ => Real.log 2) (q 1) ∧
      q 1 ≠ 0 ∧ Real.sin (q 2) ≠ 0 := by
    have hrq : ∀ᶠ q : Fin 4 → ℝ in 𝓝 p, q 1 ≠ 0 :=
      (continuous_apply 1).continuousAt.eventually_ne (ne_of_gt hr)
    have hsq : ∀ᶠ q : Fin 4 → ℝ in 𝓝 p, Real.sin (q 2) ≠ 0 :=
      (Real.continuous_sin.comp (continuous_apply 2)).continuousAt.eventually_ne hs
    filter_upwards [hrq, hsq] with q hqr hqs
    exact ⟨differentiableAt_const _, differentiableAt_const _, hqr, hqs⟩
  have hricci : staticRicciOf
      (staticConnection (fun _ => Real.log 4) (fun _ => Real.log 2)) p 0 0 = 0 := by
    rw [static_ricci_from_metric_eq _ _ p hreg]
    simp [staticRicciOf, staticGammaField, staticGamma, flrwPartial,
      Fin.sum_univ_succ, Function.update]
  have he := static_einstein_from_metric (fun _ => Real.log 4) (fun _ => Real.log 2)
    Set.univ isOpen_univ p (Set.mem_univ _) contDiffOn_const contDiffOn_const hr ht htpi
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hexp4 : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
  have hmixed : staticEinsteinOf (fun _ => Real.log 4) (fun _ => Real.log 2)
      (staticConnection (fun _ => Real.log 4) (fun _ => Real.log 2)) p = 1 / (2 * (p 1)^2) := by
    rw [he]
    simp only [deriv_const, Real.exp_neg, hexp2, mul_zero, zero_div, add_zero]
    ring
  refine ⟨hricci, hmixed, ?_, ?_⟩
  · rw [hmixed, hexp4]
    ring
  · simp only [staticGeometricMass, Real.exp_neg, hexp2]
    ring

end JanusAudit
