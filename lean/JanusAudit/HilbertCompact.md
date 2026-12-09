# JanusAudit/HilbertCompact — source et preuves en Markdown

[Source Lean](HilbertCompact.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `facdf3e595ba3666ac38fec94fe56ba592a3de9ecda4cc58a26fc8af526a1957`.
- Déclarations de ce fichier dans le catalogue : **4**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.hilbert_compact_nonzero_tube`
- `JanusAudit.hilbert_material_integral_of_compact`
- `JanusAudit.hilbert_material_integral_of_compact_data`
- `JanusAudit.hilbert_compact_det_margin`

## Portée enregistrée

Compact topological X, continuous real f(t,x), f(0,x) nonzero at every x imply a common positive radius with f(t,x) nonzero for every x. Generic analytic support for det(N+tH); no explicit quantitative determinant margin or Lorentz signature.

Compact X with finite Borel measure; continuous affine determinant, pointwise initial invertibility and symmetric H; actual common material directional derivative ell(t,x) on a positive parameter ball; continuous density slices and jointly continuous constructed variation on the closed parameter tube. Derives uniform invertibility radius, all measurability/integrability and a constant integrable derivative bound, then reuses hilbert\_material\_integral\_of\_deriv\_bound. Continuity from primitive matter data remains unproved; no full action, cross terms or conservation.

Compact topological X with a fixed finite Borel measure; finite real matrices; N,H continuous, det N nonzero everywhere, H symmetric. On an open neighborhood U of the initial graph, L and its actual matrix Frechet differential A are jointly continuous, with HasFDerivAt of each matrix fibre. Constructs a common closed admissible parameter tube, the common directional differential ell, density and variation continuity, all measurable/integrable premises and a constant dominating bound. Applies the existing compact and derivative-bound corollaries without repeating volume, tensor or interchange calculations. No spatial differentiability, Lorentz signature, field-space Frechet derivative, full action, cross terms, matter equations or conservation. Coordinate restriction of measure is not separately formalized.

Compact topological X; finite real matrices; continuous N,H; det N(x) nonzero at every x. For every prescribed r\>0 constructs 0\<epsilon\<r and delta\>0 such that delta\<=abs(det(N(x)+t H(x))) for every x and every t in the closed interval \[-epsilon,epsilon\]. Reuses the existing nonzero tube theorem and the extreme value theorem; empty X included. Margin is a conclusion, not a premise, and is existential rather than numerical. No measure, matter or symmetry premise; no Lorentz signature, covariant determinant bound, coordinate integral transport, full action or conservation conclusion. Analytic support for the inverse-metric variations in (80),(81),(84), not a printed claim of the paper.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.HilbertIntegral
import Mathlib.Topology.Instances.Matrix

/-!
EPJC 84:1226 (2024), p.14 (80), p.15 (81),(84).
Compact-domain analytic support for ONE material term. The topology and finite
Borel measure are additional hypotheses, not assertions made by the paper.
The primitive-data corollary derives continuity of the constructed densities
from a jointly continuous material function and its matrix differential on an
open neighborhood of the initial graph. Lorentz signature and the full action
remain outside this module. No volume, tensor or differentiation-under-integral calculation is
repeated.
-/
namespace JanusAudit
open MeasureTheory Filter Metric Set
open scoped Topology

/-- Compactness upgrades initial nonvanishing to a common parameter radius.
Apply f(t,x) = det(N(x)+t H(x)); continuity must be justified for the data. -/
theorem hilbert_compact_nonzero_tube
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : ℝ × X → ℝ) (hf : Continuous f) (h0 : ∀ x, f (0, x) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ ball (0 : ℝ) ε, ∀ x, f (t, x) ≠ 0 := by
  have ho : IsOpen {p : ℝ × X | f p ≠ 0} := isOpen_ne.preimage hf
  have hs : ({0} : Set ℝ) ×ˢ (univ : Set X) ⊆ {p | f p ≠ 0} := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    have ht0 : t = 0 := ht
    subst t
    exact h0 x
  obtain ⟨u, v, hu, _, hzu, hxv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hzu (show (0 : ℝ) ∈ ({0} : Set ℝ) by simp)))
  exact ⟨ε, hε, fun t ht x => huv ⟨hball ht, hxv (mem_univ x)⟩⟩

/-- Compact finite-measure corollary of the existing derivative-bound theorem.
The closed tube is used only to bound the already constructed variation.
Density slices and the variation on that tube must be continuous. Material
directional derivatives remain premises; no derivative of the integral is assumed. -/
theorem hilbert_material_integral_of_compact
    {X n : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype n] [DecidableEq n]
    (ν : Measure X) [IsFiniteMeasure ν]
    (N H : X → Matrix n n ℝ) (L : X → Matrix n n ℝ → ℝ)
    (ell : ℝ → X → (Matrix n n ℝ) →ₗ[ℝ] ℝ)
    (r : ℝ) (hr : 0 < r)
    (hdet : Continuous (fun p : ℝ × X => (N p.2 + p.1 • H p.2).det))
    (hN : ∀ x, (N x).det ≠ 0) (hH : ∀ x, (H x).transpose = H x)
    (hL : ∀ x, ∀ t ∈ ball (0 : ℝ) r, ∀ K : Matrix n n ℝ,
      K.transpose = K → HasDerivAt
        (fun s : ℝ => L x ((N x + t • H x) + s • K)) (ell t x K) 0)
    (hF : ∀ t ∈ ball (0 : ℝ) r, Continuous (hilbertMaterialDensity N H L t))
    (hD : ContinuousOn (fun p : ℝ × X =>
      hilbertMaterialVariation (fun y => N y + p.1 • H y) H L (ell p.1) p.2)
      (Icc (-r) r ×ˢ (univ : Set X))) :
    Integrable (hilbertMaterialVariation N H L (ell 0)) ν ∧
    HasDerivAt (fun t : ℝ => ∫ x, hilbertMaterialDensity N H L t x ∂ν)
      (∫ x, hilbertMaterialVariation N H L (ell 0) x ∂ν) 0 := by
  obtain ⟨δ, hδ, hδN⟩ := hilbert_compact_nonzero_tube
    (fun p : ℝ × X => (N p.2 + p.1 • H p.2).det) hdet
    (by simpa only [zero_smul, add_zero] using hN)
  let ε := min δ r
  have hε : 0 < ε := lt_min hδ hr
  have hsub : ball (0 : ℝ) ε ⊆ ball (0 : ℝ) r := ball_subset_ball (min_le_right _ _)
  have hzero : (0 : ℝ) ∈ ball (0 : ℝ) r := mem_ball_self hr
  have hclosed (t : ℝ) (ht : t ∈ ball (0 : ℝ) r) : t ∈ Icc (-r) r := by
    have habs : |t| < r := by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set X))).exists_bound_of_continuousOn hD
  have hV : Continuous (hilbertMaterialVariation N H L (ell 0)) := by
    have hc := hD.comp (continuous_const.prod_mk continuous_id).continuousOn
      (show MapsTo (fun x : X => ((0 : ℝ), x)) univ (Icc (-r) r ×ˢ univ) from
        fun x _ => ⟨hclosed 0 hzero, mem_univ x⟩)
    simpa only [← continuous_iff_continuousOn_univ, Function.comp_def, zero_smul, add_zero] using hc
  have hF0 := hF 0 hzero
  obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (univ : Set X)).exists_bound_of_continuousOn hF0.continuousOn
  have hint : Integrable (hilbertMaterialDensity N H L 0) ν :=
    (integrable_const B).mono' hF0.aestronglyMeasurable (Filter.eventually_of_forall (fun x => hB x (mem_univ x)))
  apply hilbert_material_integral_of_deriv_bound ν N H L ell ε hε (fun _ => C)
  · exact Filter.eventually_of_forall (fun x t ht => hδN t (ball_subset_ball (min_le_left _ _) ht) x)
  · exact Filter.eventually_of_forall hH
  · exact Filter.eventually_of_forall (fun x t ht K hK => hL x t (hsub ht) K hK)
  · filter_upwards [ball_mem_nhds (0 : ℝ) hε] with t ht
    exact (hF t (hsub ht)).aestronglyMeasurable
  · exact hint
  · exact hV.aestronglyMeasurable
  · exact Filter.eventually_of_forall (fun x t ht => hC (t, x) ⟨hclosed t (hsub ht), mem_univ x⟩)
  · exact integrable_const C

/-- Primitive compact-domain contract for one material term of (80),(84).
No density continuity, measurable integrand, initial integrability, common
radius or dominating function is assumed. The matrix differential is genuine
and jointly continuous on an open neighborhood of the initial graph. -/
theorem hilbert_material_integral_of_compact_data
    {X n : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype n] [DecidableEq n]
    (ν : Measure X) [IsFiniteMeasure ν]
    (N H : X → Matrix n n ℝ) (L : X → Matrix n n ℝ → ℝ)
    (A : X × (n → n → ℝ) → ((n → n → ℝ) →L[ℝ] ℝ))
    (U : Set (X × Matrix n n ℝ)) (hU : IsOpen U)
    (hgraph : ∀ x, (x, N x) ∈ U)
    (hNc : Continuous N) (hHc : Continuous H)
    (hN : ∀ x, (N x).det ≠ 0) (hH : ∀ x, (H x).transpose = H x)
    (hLc : ContinuousOn (fun q : X × Matrix n n ℝ => L q.1 q.2) U)
    (hAc : ContinuousOn A U)
    (hLA : ∀ q ∈ U, HasFDerivAt (fun M : n → n → ℝ => L q.1 M) (A q) q.2) :
    Integrable (hilbertMaterialVariation N H L
      (fun x => (A (x, N x)).toLinearMap)) ν ∧
    HasDerivAt (fun t : ℝ => ∫ x, hilbertMaterialDensity N H L t x ∂ν)
      (∫ x, hilbertMaterialVariation N H L
        (fun y => (A (y, N y)).toLinearMap) x ∂ν) 0 := by
  let P : ℝ × X → Matrix n n ℝ := fun p => N p.2 + p.1 • H p.2
  let Q : ℝ × X → X × Matrix n n ℝ := fun p => (p.2, P p)
  have hP : Continuous P := (hNc.comp continuous_snd).add
    (continuous_fst.smul (hHc.comp continuous_snd))
  have hQ : Continuous Q := continuous_snd.prod_mk hP
  let W : Set (ℝ × X) := Q ⁻¹' U ∩ {p | (P p).det ≠ 0}
  have hW : IsOpen W := (hU.preimage hQ).inter (isOpen_ne.preimage hP.matrix_det)
  have hzero : ({0} : Set ℝ) ×ˢ (univ : Set X) ⊆ W := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    have ht0 : t = 0 := ht
    subst t
    simpa [W, Q, P] using And.intro (hgraph x) (hN x)
  obtain ⟨u, v, hu, _, hzu, hxv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW hzero
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
    (hu.mem_nhds (hzu (show (0 : ℝ) ∈ ({0} : Set ℝ) by simp)))
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrd : r < δ := half_lt_self hδ
  let S : Set (ℝ × X) := Icc (-r) r ×ˢ univ
  have hSW : S ⊆ W := by
    intro p hp
    have habs : |p.1| ≤ r := abs_le.mpr hp.1
    have ht : p.1 ∈ ball (0 : ℝ) δ := by
      simpa only [mem_ball, Real.dist_eq, sub_zero] using lt_of_le_of_lt habs hrd
    exact huv ⟨hb ht, hxv (mem_univ p.2)⟩
  have hSU : MapsTo Q S U := fun p hp => (hSW hp).1
  have hInv : ContinuousOn (fun p => (P p)⁻¹) S := by
    intro p hp
    have hi : ContinuousAt Ring.inverse (P p).det := by
      have he : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext fun z => Ring.inverse_eq_inv z
      rw [he]
      exact continuousAt_inv₀ (hSW hp).2
    exact ((continuousAt_matrix_inv (P p) hi).comp hP.continuousAt).continuousWithinAt
  have hVol : ContinuousOn (fun p => hilbertVolume (P p)) S := by
    exact Real.continuous_sqrt.comp_continuousOn
      (continuous_id.matrix_det.comp_continuousOn hInv).abs
  have hLpath : ContinuousOn (fun p : ℝ × X => L p.2 (P p)) S :=
    hLc.comp hQ.continuousOn hSU
  have hApath : ContinuousOn (fun p => A (Q p)) S :=
    hAc.comp hQ.continuousOn hSU
  let ell := fun (t : ℝ) (x : X) => (A (x, N x + t • H x)).toLinearMap
  have hD : ContinuousOn (fun p : ℝ × X =>
      hilbertMaterialVariation (fun y => N y + p.1 • H y) H L (ell p.1) p.2) S := by
    apply (hVol.neg.div_const 2).mul
    apply continuousOn_finset_sum
    intro i _
    apply continuousOn_finset_sum
    intro j _
    have hij : ContinuousOn (fun p => (P p)⁻¹ i j) S :=
      (continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hInv)
    have haj : ContinuousOn (fun p => A (Q p) (hilbertComponentProbe i j)) S :=
      hApath.clm_apply continuousOn_const
    exact ((hLpath.mul hij).sub (continuousOn_const.mul haj)).mul
      ((hHc.comp continuous_snd).matrix_elem i j).continuousOn
  have hclosed (t : ℝ) (ht : t ∈ ball (0 : ℝ) r) : t ∈ Icc (-r) r := by
    have habs : |t| < r := by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩
  have hF : ∀ t ∈ ball (0 : ℝ) r, Continuous (hilbertMaterialDensity N H L t) := by
    intro t ht
    have hc := (hVol.mul hLpath).comp
      (continuous_const.prod_mk continuous_id).continuousOn
      (show MapsTo (fun x : X => (t, x)) univ S from
        fun x _ => ⟨hclosed t ht, mem_univ x⟩)
    exact continuous_iff_continuousOn_univ.mpr hc
  have result := hilbert_material_integral_of_compact ν N H L ell r hr
    hP.matrix_det hN hH (fun x t ht K _ =>
      hilbert_material_direction_of_fderiv (N x + t • H x) K (L x)
        (A (x, N x + t • H x))
        (hLA (Q (t, x)) (hSU ⟨hclosed t ht, mem_univ x⟩))) hF hD
  simpa only [ell, zero_smul, add_zero] using result

/-- Uniform determinant margin on a closed affine tube, below any prescribed
positive radius. Analytic support for EPJC 84:1226 (2024), p.14 (80), p.15
(81),(84): N represents the inverse metric. Compactness and continuity are
additional hypotheses. The margin is existential, not a numerical estimate;
neither symmetry nor Lorentz signature is asserted. The empty X case is included. -/
theorem hilbert_compact_det_margin
    {X n : Type*} [TopologicalSpace X] [CompactSpace X]
    [Fintype n] [DecidableEq n]
    (N H : X → Matrix n n ℝ) (hNc : Continuous N) (hHc : Continuous H)
    (hN : ∀ x, (N x).det ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Icc (-ε) ε, ∀ x, δ ≤ |(N x + t • H x).det| := by
  classical
  let f : ℝ × X → ℝ := fun p => (N p.2 + p.1 • H p.2).det
  have hf : Continuous f :=
    ((hNc.comp continuous_snd).add
      (continuous_fst.smul (hHc.comp continuous_snd))).matrix_det
  obtain ⟨ρ, hρ, hnonzero⟩ := hilbert_compact_nonzero_tube f hf
    (by simpa only [f, zero_smul, add_zero] using hN)
  let ε : ℝ := min ρ r / 2
  have hmin : 0 < min ρ r := lt_min hρ hr
  have hε : 0 < ε := half_pos hmin
  have hερ : ε < ρ := lt_of_lt_of_le (half_lt_self hmin) (min_le_left _ _)
  have hεr : ε < r := lt_of_lt_of_le (half_lt_self hmin) (min_le_right _ _)
  have hball (t : ℝ) (ht : t ∈ Icc (-ε) ε) : t ∈ ball (0 : ℝ) ρ := by
    simpa only [mem_ball, Real.dist_eq, sub_zero] using
      lt_of_le_of_lt (abs_le.mpr ht) hερ
  by_cases hx : Nonempty X
  · obtain ⟨x₀⟩ := hx
    have hne : (Icc (-ε) ε ×ˢ (univ : Set X)).Nonempty :=
      ⟨(0, x₀), ⟨⟨neg_nonpos.mpr hε.le, hε.le⟩, mem_univ x₀⟩⟩
    obtain ⟨p, hp, hleast⟩ :=
      (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set X))).exists_isMinOn
        hne hf.abs.continuousOn
    exact ⟨ε, hε, hεr, |f p|, abs_pos.mpr (hnonzero p.1 (hball p.1 hp.1) p.2),
      fun t ht x => hleast (show (t, x) ∈ Icc (-ε) ε ×ˢ (univ : Set X) from
        ⟨ht, mem_univ x⟩)⟩
  · exact ⟨ε, hε, hεr, 1, zero_lt_one, fun _ _ x => (hx ⟨x⟩).elim⟩

end JanusAudit
````
