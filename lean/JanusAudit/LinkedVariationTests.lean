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
