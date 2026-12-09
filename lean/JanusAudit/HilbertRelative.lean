import JanusAudit.HilbertCoordinates

/-!
C7, analytic support for EPJC 84:1226 (2024), p.14 (80), footnote 21,
and p.15 (81),(84). One material term, with no metric-derivative arguments.
The relative action is the integral of the pointwise difference F(t)-F(0),
not the difference of two possibly nonintegrable absolute actions.
All material data, the second metric and coordinate Lebesgue measure are fixed.
K9 supplies the compact integral theorem; support localization is the new step.
No Lorentz signature, covariance, full action or conservation is asserted.
-/

namespace JanusAudit
open MeasureTheory Filter Metric Set
open scoped Topology

/-- A zero variation leaves the local material density unchanged and kills its
Hilbert contraction. No regularity or invertibility outside the support is used. -/
theorem hilbert_material_locality
    {X n : Type*} [Fintype n] [DecidableEq n]
    (N H : X → Matrix n n ℝ) (L : X → Matrix n n ℝ → ℝ)
    (ell : X → (Matrix n n ℝ) →ₗ[ℝ] ℝ) (x : X) (hx : H x = 0) :
    (∀ t : ℝ, hilbertMaterialDensity N H L t x -
      hilbertMaterialDensity N H L 0 x = 0) ∧
    hilbertMaterialVariation N H L ell x = 0 := by
  constructor
  · intro t
    simp [hilbertMaterialDensity, hx]
  · simp [hilbertMaterialVariation, hilbertPair, hx]

/-- C7: for a variation vanishing outside a fixed compact K in R^4, K9 implies
global integrability of the relative density near zero and of its variation,
and differentiability of the relative integral. The initial density need not
be globally integrable, measurable or regular outside K. All analytic premises
are the primitive K9 premises on K, not an assumed derivative of an action.
Empty and null-measure compacts are included. This is a directional derivative
at zero, not a Frechet derivative on a space of fields. -/
theorem hilbert_material_relative_integral
    (K : Set (Fin 4 → ℝ)) (hK : IsCompact K)
    (N H : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (L : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → ℝ)
    (A : K × (Fin 4 → Fin 4 → ℝ) → ((Fin 4 → Fin 4 → ℝ) →L[ℝ] ℝ))
    (U : Set (K × Matrix (Fin 4) (Fin 4) ℝ)) (hU : IsOpen U)
    (hgraph : ∀ x : K, (x, N x) ∈ U)
    (hNc : Continuous (fun x : K => N x)) (hHc : Continuous (fun x : K => H x))
    (hN : ∀ x : K, (N x).det ≠ 0) (hH : ∀ x : K, (H x).transpose = H x)
    (hLc : ContinuousOn (fun q : K × Matrix (Fin 4) (Fin 4) ℝ => L q.1 q.2) U)
    (hAc : ContinuousOn A U)
    (hLA : ∀ q ∈ U, HasFDerivAt (fun M : Fin 4 → Fin 4 → ℝ => L q.1 M) (A q) q.2)
    (ell : (Fin 4 → ℝ) → (Matrix (Fin 4) (Fin 4) ℝ) →ₗ[ℝ] ℝ)
    (hell : ∀ x : K, ell x = (A (x, N x)).toLinearMap)
    (hH0 : ∀ x, x ∉ K → H x = 0) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ ball (0 : ℝ) ε,
      Integrable (fun x => hilbertMaterialDensity N H L t x -
        hilbertMaterialDensity N H L 0 x) volume) ∧
    Integrable (hilbertMaterialVariation N H L ell) volume ∧
    HasDerivAt (fun t : ℝ => ∫ x, hilbertMaterialDensity N H L t x -
      hilbertMaterialDensity N H L 0 x)
      (∫ x, hilbertMaterialVariation N H L ell x) 0 := by
  classical
  let F := hilbertMaterialDensity N H L
  let V := hilbertMaterialVariation N H L ell
  let D := fun t x => F t x - F 0 x
  have hm : MeasurableSet K := hK.isClosed.measurableSet
  have hD (t : ℝ) : K.indicator (D t) = D t := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · have hz := (hilbert_material_locality N H L ell x (hH0 x hx)).1 t
      simpa only [indicator_of_not_mem hx] using hz.symm
  have hV : K.indicator V = V := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · have hz := (hilbert_material_locality N H L ell x (hH0 x hx)).2
      simpa only [indicator_of_not_mem hx] using hz.symm
  obtain ⟨⟨ε, hε, hFi⟩, hVi, hd⟩ := hilbert_material_integral_on_coordinates
    K hK N H L A U hU hgraph hNc hHc hN hH hLc hAc hLA ell hell
  have hF0 : IntegrableOn (F 0) K volume := hFi 0 (mem_ball_self hε)
  have hDi (t : ℝ) (ht : t ∈ ball (0 : ℝ) ε) : Integrable (D t) volume := by
    rw [← hD t]
    have hDt : IntegrableOn (D t) K volume := (hFi t ht).sub hF0
    exact hDt.integrable_indicator hm
  have hVg : Integrable V volume := by
    rw [← hV]
    exact hVi.integrable_indicator hm
  have hDe (t : ℝ) (ht : t ∈ ball (0 : ℝ) ε) :
      (∫ x, D t x) = (∫ x in K, F t x) - ∫ x in K, F 0 x := by
    calc
      (∫ x, D t x) = ∫ x in K, D t x := by
        rw [← hD t, integral_indicator hm, hD t]
      _ = _ := integral_sub (hFi t ht) hF0
  have hVe : (∫ x, V x) = ∫ x in K, V x := by
    calc
      (∫ x, V x) = ∫ x, K.indicator V x := by rw [hV]
      _ = _ := integral_indicator hm
  refine ⟨⟨ε, hε, hDi⟩, hVg, ?_⟩
  change HasDerivAt (fun t : ℝ => ∫ x, D t x) (∫ x, V x) 0
  rw [hVe]
  apply (hd.sub_const (∫ x in K, F 0 x)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  exact hDe t ht

end JanusAudit
