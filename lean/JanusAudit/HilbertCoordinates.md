# JanusAudit/HilbertCoordinates — source et preuves en Markdown

[Source Lean](HilbertCoordinates.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `3bf8fd9d7b034eb05680a78927607cbf706f6e568d2517412e3daa027f4652ca`.
- Déclarations de ce fichier dans le catalogue : **4**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.hilbert_coordinate_measure`
- `JanusAudit.hilbert_material_density_integrable_near_zero`
- `JanusAudit.hilbert_material_integral_on_coordinates`
- `JanusAudit.hilbert_coordinate_cube_witness`

## Portée enregistrée

K compact in coordinate R^4. Constructs nu\_K=comap(Subtype.val,Lebesgue), proves nu\_K(univ)=Lebesgue(K), finiteness, and map(Subtype.val,nu\_K)=Lebesgue.restrict K. Empty and null-measure compacts included. Analytic support for one material term of (80),(84), not a printed theorem. No metric volume factor in nu\_K, no manifold or full spacetime action.

Compact topological X with finite Borel measure; finite real matrices; continuous N,H; det N nonzero everywhere; L jointly continuous on an open U containing the initial graph. Constructs one epsilon\>0 such that every density F(t,.) with |t|\<epsilon is integrable. The common tube lies inside U and the nonsingular locus. Does not assume symmetry, material differential, density integrability or domination. No differentiation conclusion in this helper.

K compact in R^4, fixed coordinate Lebesgue measure. N,H are continuous only on K; det N nonzero everywhere on K; H symmetric. L and its actual matrix Frechet differential A are jointly continuous on a relative open U in K x Mat4 containing the initial graph. ell is an arbitrary ambient extension of A(x,N(x)).toLinearMap, with equality required only on K. Proves nearby IntegrableOn F with a common positive radius, IntegrableOn V, and HasDerivAt(t -\> integral\_K F(t,x), integral\_K V(x),0). Instantiates HilbertCompact on the constructed subtype measure and transports integrability and integrals separately. No assumptions on fields outside K. No Lorentz signature, covariance, full action, crossed terms, conservation or field-space Frechet derivative.

Exact audit construction, not a matter model attributed to Janus: transports the existing symmetric off-diagonal witness N,H,L(M)=M00+M01+M10+M11 to the coordinate cube \[0,2\]^4. Density is integrable for every t; the integral has derivative 16/sqrt(3) at zero, from cube volume 16 and the existing pointwise derivative 1/sqrt(3). No recalculation of the local variation and no physical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.HilbertCompact
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
K9, EPJC 84:1226 (2024), p.14 (80), p.15 (81),(84).
One material term on a fixed compact subset of a coordinate space, with fixed
Lebesgue measure. No regularity outside the compact is required. This transports
HilbertCompact; it does not rederive the volume or material variation. The full
spacetime action in footnote 21, Lorentz signature and covariance are excluded.
-/
namespace JanusAudit
open MeasureTheory Filter Metric Set
open scoped Topology

/-- Coordinate measure on the subtype; its pushforward is restricted Lebesgue. -/
noncomputable def hilbertCoordinateMeasure (K : Set (Fin 4 → ℝ)) : Measure K :=
  Measure.comap ((↑) : K → (Fin 4 → ℝ)) volume

/-- Construction includes finiteness, without assuming positive volume or K nonempty. -/
theorem hilbert_coordinate_measure (K : Set (Fin 4 → ℝ)) (hK : IsCompact K) :
    hilbertCoordinateMeasure K univ = volume K ∧
    IsFiniteMeasure (hilbertCoordinateMeasure K) ∧
    (hilbertCoordinateMeasure K).map ((↑) : K → (Fin 4 → ℝ)) = volume.restrict K := by
  have hm : MeasurableSet K := hK.isClosed.measurableSet
  have he : hilbertCoordinateMeasure K univ = volume K := by
    rw [hilbertCoordinateMeasure, comap_subtype_coe_apply hm]
    simp
  exact ⟨he, ⟨by rw [he]; exact hK.measure_lt_top⟩,
    map_comap_subtype_coe hm volume⟩

/-- Nearby densities are integrable on ONE common parameter neighborhood.
No material differential or symmetry is required for this analytic step. -/
theorem hilbert_material_density_integrable_near_zero
    {X n : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype n] [DecidableEq n]
    (ν : Measure X) [IsFiniteMeasure ν]
    (N H : X → Matrix n n ℝ) (L : X → Matrix n n ℝ → ℝ)
    (U : Set (X × Matrix n n ℝ)) (hU : IsOpen U)
    (hgraph : ∀ x, (x, N x) ∈ U)
    (hNc : Continuous N) (hHc : Continuous H)
    (hN : ∀ x, (N x).det ≠ 0)
    (hLc : ContinuousOn (fun q : X × Matrix n n ℝ => L q.1 q.2) U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ ball (0 : ℝ) ε,
      Integrable (hilbertMaterialDensity N H L t) ν := by
  let P : ℝ × X → Matrix n n ℝ := fun p => N p.2 + p.1 • H p.2
  let Q : ℝ × X → X × Matrix n n ℝ := fun p => (p.2, P p)
  have hP : Continuous P := (hNc.comp continuous_snd).add
    (continuous_fst.smul (hHc.comp continuous_snd))
  have hQ : Continuous Q := continuous_snd.prod_mk hP
  let W : Set (ℝ × X) := Q ⁻¹' U ∩ {p | (P p).det ≠ 0}
  have hW : IsOpen W := (hU.preimage hQ).inter (isOpen_ne.preimage hP.matrix_det)
  have hz : ({0} : Set ℝ) ×ˢ (univ : Set X) ⊆ W := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    have ht0 : t = 0 := ht
    subst t
    simpa [W, Q, P] using And.intro (hgraph x) (hN x)
  obtain ⟨u, v, hu, _, hzu, hxv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW hz
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
    (hu.mem_nhds (hzu (show (0 : ℝ) ∈ ({0} : Set ℝ) by simp)))
  refine ⟨ε, hε, ?_⟩
  intro t ht
  have hw (x : X) : (t, x) ∈ W := huv ⟨hb ht, hxv (mem_univ x)⟩
  have hPt : Continuous (fun x => N x + t • H x) := hNc.add (hHc.const_smul t)
  have hi : Continuous (fun x => (N x + t • H x)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hinv : ContinuousAt Ring.inverse (N x + t • H x).det := by
      have he : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext fun z => Ring.inverse_eq_inv z
      rw [he]
      exact continuousAt_inv₀ (hw x).2
    have hPi : ContinuousAt (fun M : Matrix n n ℝ => M⁻¹) (N x + t • H x) :=
      continuousAt_matrix_inv _ hinv
    exact hPi.comp (f := fun y => N y + t • H y) (hPt.continuousAt (x := x))
  have hl : Continuous (fun x => L x (N x + t • H x)) := by
    apply continuous_iff_continuousOn_univ.mpr
    exact hLc.comp (continuous_id.prod_mk hPt).continuousOn (fun x _ => (hw x).1)
  have hf : Continuous (hilbertMaterialDensity N H L t) :=
    (Real.continuous_sqrt.comp hi.matrix_det.abs).mul hl
  obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (univ : Set X)).exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.eventually_of_forall (fun x => hB x (mem_univ x)))

/-- K9: finite coordinate measure, nearby integrability, and first variation.
All continuity assumptions are relative to K. L has no metric-derivative
arguments; all independent material data and the second metric remain fixed.
The conclusion is directional at zero, not a field-space Frechet derivative. -/
theorem hilbert_material_integral_on_coordinates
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
    (hell : ∀ x : K, ell x = (A (x, N x)).toLinearMap) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ ball (0 : ℝ) ε,
      IntegrableOn (hilbertMaterialDensity N H L t) K volume) ∧
    IntegrableOn (hilbertMaterialVariation N H L ell) K volume ∧
    HasDerivAt (fun t : ℝ => ∫ x in K, hilbertMaterialDensity N H L t x)
      (∫ x in K, hilbertMaterialVariation N H L ell x) 0 := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν := hilbertCoordinateMeasure K
  have hm := hK.isClosed.measurableSet
  obtain ⟨_, hfin, hmap⟩ := hilbert_coordinate_measure K hK
  letI : IsFiniteMeasure ν := hfin
  have htrans (f : (Fin 4 → ℝ) → ℝ) :
      IntegrableOn f K volume ↔ Integrable (fun x : K => f x) ν := by
    rw [IntegrableOn, ← hmap]
    exact (MeasurableEmbedding.subtype_coe hm).integrable_map_iff
  obtain ⟨ε, hε, hεi⟩ := hilbert_material_density_integrable_near_zero ν
    (fun x : K => N x) (fun x : K => H x) (fun x : K => L x)
    U hU hgraph hNc hHc hN hLc
  have hvar : (fun x : K => (A (x, N x)).toLinearMap) = (fun x : K => ell x) :=
    funext fun x => (hell x).symm
  obtain ⟨hi, hd⟩ := hilbert_material_integral_of_compact_data ν
    (fun x : K => N x) (fun x : K => H x) (fun x : K => L x)
    A U hU hgraph hNc hHc hN hH hLc hAc hLA
  rw [hvar] at hi hd
  refine ⟨⟨ε, hε, fun t ht => (htrans _).mpr (hεi t ht)⟩, (htrans _).mpr hi, ?_⟩
  have he (f : (Fin 4 → ℝ) → ℝ) : (∫ x : K, f x ∂ν) = ∫ x in K, f x :=
    integral_subtype_comap hm f
  change HasDerivAt (fun t : ℝ => ∫ x : K, hilbertMaterialDensity N H L t x ∂ν)
    (∫ x : K, hilbertMaterialVariation N H L ell x ∂ν) 0 at hd
  have heF : (fun t : ℝ => ∫ x : K, hilbertMaterialDensity N H L t x ∂ν) =
      (fun t : ℝ => ∫ x in K, hilbertMaterialDensity N H L t x) :=
    funext fun t => he (hilbertMaterialDensity N H L t)
  rw [heF, he (hilbertMaterialVariation N H L ell)] at hd
  exact hd

/-- Exact normalization test on [0,2]^4, using the existing off-diagonal
material witness. This test function is not attributed to the publication. -/
theorem hilbert_coordinate_cube_witness :
    (∀ t : ℝ, IntegrableOn
      (fun _ : Fin 4 → ℝ => hilbertVolume (hilbertWitnessN + t • hilbertWitnessH) *
        hilbertWitnessL (hilbertWitnessN + t • hilbertWitnessH))
      (Icc (fun _ => 0) (fun _ => 2)) volume) ∧
    HasDerivAt (fun t : ℝ => ∫ _x in Icc (fun _ : Fin 4 => (0 : ℝ)) (fun _ => 2),
      hilbertVolume (hilbertWitnessN + t • hilbertWitnessH) *
        hilbertWitnessL (hilbertWitnessN + t • hilbertWitnessH)) (16 / Real.sqrt 3) 0 := by
  let K : Set (Fin 4 → ℝ) := Icc (fun _ => 0) (fun _ => 2)
  have hK : IsCompact K := isCompact_Icc
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hm : (volume K).toReal = 16 := by
    rw [Real.volume_Icc_pi_toReal (show (fun _ : Fin 4 => (0 : ℝ)) ≤ (fun _ => 2) by
      intro i; norm_num)]
    norm_num
  have he (t : ℝ) :
      (∫ _x in K, hilbertVolume (hilbertWitnessN + t • hilbertWitnessH) *
        hilbertWitnessL (hilbertWitnessN + t • hilbertWitnessH)) =
      16 * (hilbertVolume (hilbertWitnessN + t • hilbertWitnessH) *
        hilbertWitnessL (hilbertWitnessN + t • hilbertWitnessH)) := by
    rw [integral_const, Measure.restrict_apply_univ, hm, smul_eq_mul]
  refine ⟨fun t => integrable_const _, ?_⟩
  change HasDerivAt (fun t : ℝ => ∫ _x in K,
    hilbertVolume (hilbertWitnessN + t • hilbertWitnessH) *
      hilbertWitnessL (hilbertWitnessN + t • hilbertWitnessH)) (16 / Real.sqrt 3) 0
  simp_rw [he]
  simpa only [div_eq_mul_inv] using hilbert_witness_material.2.1.const_mul 16

end JanusAudit
````
