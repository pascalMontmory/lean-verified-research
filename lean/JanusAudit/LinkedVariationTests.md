# JanusAudit/LinkedVariationTests — source et preuves en Markdown

[Source Lean](LinkedVariationTests.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `1663478e9c15dfc3052b44a34e553cb3ac0a35106408355860d2e9fe216c9032`.
- Déclarations de ce fichier dans le catalogue : **8**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `JanusAudit.symmetricVariationTest_symmetric`
- `JanusAudit.symmetricVariationTest_tsupport`
- `JanusAudit.symmetricVariationTest_admissible`
- `JanusAudit.variationPair_symmetricVariationTest`
- `JanusAudit.scalar_tests_of_symmetric_stationarity`
- `JanusAudit.scalar_test_setIntegral_eq_integral`
- `JanusAudit.scalar_test_integrable`
- `JanusAudit.scalar_tests_on_univ_of_symmetric_stationarity`

## Portée enregistrée

Symmetry of h=phi(Eij+Eji)/2 for all i,j in Fin 4, including diagonal tests, arbitrary real phi on the common coordinate space R4. Intended coefficient C=w+F+-w-F- from (22) restricted by (14). No derivation of the action, boundary cancellation, metric-path admissibility, independent vanishing of F+ or F-, or empirical validation. Candidate pending fresh whole-project compilation and two independent final reviews. Source: Petit and D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6; PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. This per-declaration source differs from the legacy top-level 2024 publication metadata.

Topological support of the constructed tensor test is contained in tsupport phi, with no continuity or nonzero assumption on phi. Intended coefficient C=w+F+-w-F- from (22) restricted by (14). No derivation of the action, boundary cancellation, metric-path admissibility, independent vanishing of F+ or F-, or empirical validation. Candidate pending fresh whole-project compilation and two independent final reviews. Source: Petit and D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6; PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. This per-declaration source differs from the legacy top-level 2024 publication metadata.

For phi globally C-infinity, HasCompactSupport phi and tsupport phi subset U, constructs a symmetric tensor with smooth components, compact support and tsupport subset U. U is any subset of R4; metric-path admissibility is not established. Intended coefficient C=w+F+-w-F- from (22) restricted by (14). No derivation of the action, boundary cancellation, metric-path admissibility, independent vanishing of F+ or F-, or empirical validation. Candidate pending fresh whole-project compilation and two independent final reviews. Source: Petit and D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6; PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. This per-declaration source differs from the legacy top-level 2024 publication metadata.

For a symmetric real 4x4 array C, computes the coordinate contraction with phi(Eij+Eji)/2 as phi\*Cij, including i=j. This is a density/inverse-tensor pairing, not a metric inner product. Intended coefficient C=w+F+-w-F- from (22) restricted by (14). No derivation of the action, boundary cancellation, metric-path admissibility, independent vanishing of F+ or F-, or empirical validation. Candidate pending fresh whole-project compilation and two independent final reviews. Source: Petit and D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6; PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. This per-declaration source differs from the legacy top-level 2024 publication metadata.

For an arbitrary measure mu on a measurable R4, any U, a globally symmetric array field C, and vanishing restricted integrals of C:h for ALL IsVariationTest U h, proves the scalar restricted test integral phi\*Cij vanishes for every smooth compact phi with tsupport subset U. No integrability or continuity is needed for this equality of identical integrands under the total Bochner integral. These hypotheses alone are NOT claimed to imply C=0; local integrability, openness, the fundamental lemma and support conversion are residual obligations. Intended coefficient C=w+F+-w-F- from (22) restricted by (14). No derivation of the action, boundary cancellation, metric-path admissibility, independent vanishing of F+ or F-, or empirical validation. Candidate pending fresh whole-project compilation and two independent final reviews. Source: Petit and D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6; PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. This per-declaration source differs from the legacy top-level 2024 publication metadata.

For any measurable structure, measure mu, set U and real functions f, phi with tsupport phi subset U, the restricted integral of phi\*f equals the whole-space integral. Neither openness, a negligible boundary nor integrability is needed for this identity of total Bochner integrals. This identity alone gives no local conclusion. Audit preparation of C=w+F+-w-F- from Petit–D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6, PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. No action derivative, admissibility of metric paths, separate field equations or empirical validation. Candidate pending full compilation and two independent final reviews; per-declaration 2015 provenance overrides legacy top-level 2024 metadata.

For a measurable R4 whose open sets are measurable, any measure mu, coefficient f locally integrable on U and globally continuous compactly supported phi with tsupport phi subset U, proves Integrable (phi\*f) mu. No global integrability or continuous extension of f across the boundary is assumed. This supplies genuine integrability of the scalar test products, without claiming local nullity. Audit preparation of C=w+F+-w-F- from Petit–D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6, PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. No action derivative, admissibility of metric paths, separate field equations or empirical validation. Candidate pending full compilation and two independent final reviews; per-declaration 2015 provenance overrides legacy top-level 2024 metadata.

For any measure mu, arbitrary U and tensor field C symmetric on U only, vanishing restricted contractions against ALL IsVariationTest U h gives whole-space scalar test integral phi\*Cij=0 for each i,j and smooth compact phi supported topologically in U. No symmetry outside U, integrability, openness or local nullity is assumed. Local integrability and the scalar fundamental lemma remain necessary for the subsequent almost-everywhere conclusion. Audit preparation of C=w+F+-w-F- from Petit–D’Agostini, ASS 357:67 (2015), DOI 10.1007/s10509-015-2250-6, PDF p.5 (14), p.6 (22)-(23), SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508. No action derivative, admissibility of metric paths, separate field equations or empirical validation. Candidate pending full compilation and two independent final reviews; per-declaration 2015 provenance overrides legacy top-level 2024 metadata.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Support
import Mathlib.Tactic.Ring

/-!
Preparatory localization for Petit--D'Agostini, ASS 357:67 (2015),
PDF p.5 (14), p.6 (22)--(23), source src-2015-lagrangian.
PDF SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508.
In a common coordinate chart, C is the density w+ F+ - w- F-.
The contraction is the coordinate sum C_ab h^ab, not a metric inner product.
We construct smooth compact symmetric tests extracting each component of C.
Stationarity for ALL these tests is an explicit analytic premise, not derived
from the action here. Neither vanishing of C nor the two field equations is
assumed or concluded. The scalar fundamental lemma remains a separate step.
-/

namespace JanusAudit

open MeasureTheory Function
open scoped BigOperators

abbrev VariationPoint := Fin 4 → ℝ
abbrev VariationTensor := Fin 4 → Fin 4 → ℝ

/-- Coordinate contraction of a tensor density with an inverse metric variation. -/
noncomputable def variationPair (C h : VariationTensor) : ℝ :=
  ∑ a, ∑ b, C a b * h a b

/-- The test φ(Eij + Eji)/2, including i = j without double counting. -/
noncomputable def symmetricVariationTest (i j : Fin 4) (φ : VariationPoint → ℝ)
    (x : VariationPoint) : VariationTensor := fun a b =>
  (if a = i then if b = j then φ x / 2 else 0 else 0) +
  (if a = j then if b = i then φ x / 2 else 0 else 0)

/-- Explicit test class used by this audit; not asserted to be the article's full class. -/
def IsVariationTest (U : Set VariationPoint) (h : VariationPoint → VariationTensor) : Prop :=
  (∀ x a b, h x a b = h x b a) ∧
  (∀ a b, ContDiff ℝ ⊤ (fun x => h x a b)) ∧
  HasCompactSupport h ∧ tsupport h ⊆ U

theorem symmetricVariationTest_symmetric (i j : Fin 4) (φ : VariationPoint → ℝ)
    (x : VariationPoint) (a b : Fin 4) :
    symmetricVariationTest i j φ x a b = symmetricVariationTest i j φ x b a := by
  simp only [symmetricVariationTest]
  split_ifs <;> simp_all

theorem symmetricVariationTest_tsupport (i j : Fin 4) (φ : VariationPoint → ℝ) :
    tsupport (symmetricVariationTest i j φ) ⊆ tsupport φ := by
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [mem_support, not_not] at hx ⊢
  funext a b
  simp [symmetricVariationTest, hx]

theorem symmetricVariationTest_admissible (U : Set VariationPoint) (i j : Fin 4)
    (φ : VariationPoint → ℝ) (hφ : ContDiff ℝ ⊤ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    IsVariationTest U (symmetricVariationTest i j φ) := by
  refine ⟨symmetricVariationTest_symmetric i j φ, ?_, ?_,
    (symmetricVariationTest_tsupport i j φ).trans hs⟩
  · intro a b
    simp only [symmetricVariationTest]
    split_ifs <;> first
      | exact (hφ.div_const 2).add (hφ.div_const 2)
      | exact (hφ.div_const 2).add contDiff_const
      | exact contDiff_const.add (hφ.div_const 2)
      | exact contDiff_const
  · exact hc.of_isClosed_subset isClosed_closure (symmetricVariationTest_tsupport i j φ)

theorem variationPair_symmetricVariationTest (C : VariationTensor)
    (hC : ∀ a b, C a b = C b a) (i j : Fin 4)
    (φ : VariationPoint → ℝ) (x : VariationPoint) :
    variationPair C (symmetricVariationTest i j φ x) = φ x * C i j := by
  simp [variationPair, symmetricVariationTest, mul_add, Finset.sum_add_distrib,
    mul_ite, hC j i]
  ring

/-- Tensor stationarity yields every scalar test identity; no pointwise field
equation is inserted among the assumptions. The integral is over U. -/
theorem scalar_tests_of_symmetric_stationarity (U : Set VariationPoint)
    [MeasurableSpace VariationPoint] (μ : Measure VariationPoint)
    (C : VariationPoint → VariationTensor) (hC : ∀ x a b, C x a b = C x b a)
    (hstationary : ∀ h, IsVariationTest U h →
      (∫ x in U, variationPair (C x) (h x) ∂μ) = 0)
    (i j : Fin 4) (φ : VariationPoint → ℝ) (hφ : ContDiff ℝ ⊤ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    (∫ x in U, φ x * C x i j ∂μ) = 0 := by
  have ht := hstationary (symmetricVariationTest i j φ)
    (symmetricVariationTest_admissible U i j φ hφ hc hs)
  simpa only [variationPair_symmetricVariationTest _ (hC _) i j φ] using ht

/-- Support conversion for the scalar fundamental lemma; no boundary-measure
assumption, openness or integrability is needed for this identity. -/
theorem scalar_test_setIntegral_eq_integral (U : Set VariationPoint)
    [MeasurableSpace VariationPoint] (μ : Measure VariationPoint)
    (f φ : VariationPoint → ℝ) (hs : tsupport φ ⊆ U) :
    (∫ x in U, φ x * f x ∂μ) = ∫ x, φ x * f x ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : φ x = 0 := image_eq_zero_of_nmem_tsupport (fun h => hx (hs h))
  simp only [hz, zero_mul]

/-- Genuine integrability of compact scalar test products, assuming only local
integrability of the coefficient on U. No regular extension across its boundary. -/
theorem scalar_test_integrable (U : Set VariationPoint)
    [MeasurableSpace VariationPoint] (μ : Measure VariationPoint)
    [OpensMeasurableSpace VariationPoint]
    (f φ : VariationPoint → ℝ) (hf : LocallyIntegrableOn f U μ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun x => φ x * f x) μ := by
  have hi : IntegrableOn f (tsupport φ) μ := (hf.mono_set hs).integrableOn_isCompact hc
  have hp : IntegrableOn (fun x => φ x * f x) (tsupport φ) μ :=
    hi.continuousOn_mul hφ.continuousOn hc
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hp
  intro x hx
  by_contra hn
  have hz : φ x = 0 := image_eq_zero_of_nmem_tsupport hn
  exact hx (by simp [hz])

/-- The scalar identities in the whole-space form required by the fundamental
lemma. Symmetry is required only on U; no local conclusion is asserted here. -/
theorem scalar_tests_on_univ_of_symmetric_stationarity (U : Set VariationPoint)
    [MeasurableSpace VariationPoint] (μ : Measure VariationPoint)
    (C : VariationPoint → VariationTensor)
    (hC : ∀ x ∈ U, ∀ a b, C x a b = C x b a)
    (hstationary : ∀ h, IsVariationTest U h →
      (∫ x in U, variationPair (C x) (h x) ∂μ) = 0)
    (i j : Fin 4) (φ : VariationPoint → ℝ) (hφ : ContDiff ℝ ⊤ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    (∫ x, φ x * C x i j ∂μ) = 0 := by
  rw [← scalar_test_setIntegral_eq_integral U μ (fun x => C x i j) φ hs]
  have ht := hstationary (symmetricVariationTest i j φ)
    (symmetricVariationTest_admissible U i j φ hφ hc hs)
  have heq : (fun x => variationPair (C x) (symmetricVariationTest i j φ x)) =
      (fun x => φ x * C x i j) := by
    funext x
    by_cases hx : x ∈ U
    · exact variationPair_symmetricVariationTest (C x) (hC x hx) i j φ x
    · have hz : φ x = 0 := image_eq_zero_of_nmem_tsupport (fun h => hx (hs h))
      simp [variationPair, symmetricVariationTest, hz]
  rwa [heq] at ht

end JanusAudit
````
