import JanusAudit.FLRWRicciCompletion

/-!
Contraction prerequisite for eq-2024-bianchi, not a proof of its divergence.
Source: Petit, Margnat, Zejli, EPJC 84:1226 (2024), p.16 (92a), p.17 (97).
DOI 10.1140/epjc/s10052-024-13569-w; publisher PDF SHA256
40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
Coordinates (x0,u,theta,phi), Ricci sign inherited from flrwRicciFromMetric.
Scalar and mixed Einstein components are derived, not assumed or printed here.
C2 on an open interval suffices. Nonzero a,u,sin(theta),D are explicit;
Lorentzian +--- additionally requires D>0, and physical scales a>0.
No field equation, matter conservation or nonzero a' is used. Bianchi is not a premise.
-/

set_option maxHeartbeats 2000000
namespace JanusAudit
open Filter Topology

/-- Actual double contraction of the metric-derived covariant Ricci tensor. -/
noncomputable def flrwScalarFromMetric (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  ∑ m : Fin 4, ∑ n : Fin 4,
    flrwInverse (a (p 0)) (p 1) k (Real.sin (p 2)) m n * flrwRicciFromMetric a k p m n

/-- Raise the first index of Ricci and subtract half its trace times delta.
Neither isotropy nor the final diagonal entries occur in this definition. -/
noncomputable def flrwEinsteinMixedFromMetric
    (a : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun m n => (∑ j : Fin 4,
    flrwInverse (a (p 0)) (p 1) k (Real.sin (p 2)) m j * flrwRicciFromMetric a k p j n) -
    (1 / 2 : ℝ) * flrwScalarFromMetric a k p * (if m = n then 1 else 0)

/-- The scalar curvature is obtained by expanding the full contraction. -/
theorem flrw_scalar_from_metric_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    flrwScalarFromMetric a k p =
      -6*(a (p 0)*deriv (deriv a) (p 0)+(deriv a (p 0))^2+k)/(a (p 0))^2 := by
  unfold flrwScalarFromMetric
  rw [flrw_metric_ricci_matrix_of_contDiffOn_Ioo a k l r p haC2 hp ha0 hu hs hD]
  simp [flrwInverse, Matrix.diagonal, Fin.sum_univ_succ]
  field_simp [ha0, hu, hs, hD]
  ring

/-- All sixteen mixed Einstein entries, calculated from the metric. -/
theorem flrw_einstein_mixed_from_metric_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    flrwEinsteinMixedFromMetric a k p = Matrix.diagonal
      ![3*((deriv a (p 0))^2+k)/(a (p 0))^2,
        (2*a (p 0)*deriv (deriv a) (p 0)+(deriv a (p 0))^2+k)/(a (p 0))^2,
        (2*a (p 0)*deriv (deriv a) (p 0)+(deriv a (p 0))^2+k)/(a (p 0))^2,
        (2*a (p 0)*deriv (deriv a) (p 0)+(deriv a (p 0))^2+k)/(a (p 0))^2] := by
  unfold flrwEinsteinMixedFromMetric
  rw [flrw_scalar_from_metric_of_contDiffOn_Ioo a k l r p haC2 hp ha0 hu hs hD,
    flrw_metric_ricci_matrix_of_contDiffOn_Ioo a k l r p haC2 hp ha0 hu hs hD]
  funext m n
  fin_cases m <;> fin_cases n <;>
    simp [flrwInverse, Matrix.diagonal, Fin.sum_univ_succ] <;>
    field_simp [ha0, hu, hs, hD] <;> ring

/-- The identification holds on a neighbourhood, enabling later derivative
transfer. This theorem does not yet differentiate Einstein or prove Bianchi. -/
theorem flrw_einstein_mixed_eventuallyEq_of_contDiffOn_Ioo
    (a : ℝ → ℝ) (k l r : ℝ) (p : Fin 4 → ℝ)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r)) (hp : p 0 ∈ Set.Ioo l r)
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) (hD : 1-k*(p 1)^2 ≠ 0) :
    (fun q => flrwEinsteinMixedFromMetric a k q) =ᶠ[𝓝 p]
      (fun q => Matrix.diagonal
        ![3*((deriv a (q 0))^2+k)/(a (q 0))^2,
          (2*a (q 0)*deriv (deriv a) (q 0)+(deriv a (q 0))^2+k)/(a (q 0))^2,
          (2*a (q 0)*deriv (deriv a) (q 0)+(deriv a (q 0))^2+k)/(a (q 0))^2,
          (2*a (q 0)*deriv (deriv a) (q 0)+(deriv a (q 0))^2+k)/(a (q 0))^2]) := by
  have hd : DifferentiableOn ℝ a (Set.Ioo l r) := haC2.differentiableOn (by norm_num)
  have hreg := flrw_regular_nhds_of_differentiableOn_Ioo a k l r p hd hp ha0 hu hs hD
  have htime : ∀ᶠ q : Fin 4 → ℝ in 𝓝 p, q 0 ∈ Set.Ioo l r :=
    (continuous_apply 0).continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hp)
  filter_upwards [hreg, htime] with q hq hqi
  exact flrw_einstein_mixed_from_metric_of_contDiffOn_Ioo a k l r q haC2 hqi
    hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2

end JanusAudit
