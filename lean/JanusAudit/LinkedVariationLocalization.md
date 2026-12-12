# JanusAudit/LinkedVariationLocalization — source et preuves en Markdown

[Source Lean](LinkedVariationLocalization.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `1ad5b9e26ed1bacb73a11cdc546ba8038bbc7d6e36e7251861acffbc9722e946`.
- Déclarations de ce fichier dans le catalogue : **4**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `JanusAudit.variationPair_integrable_of_continuousOn`
- `JanusAudit.tensor_zero_of_symmetric_stationarity`
- `JanusAudit.symmetric_stationarity_of_tensor_zero`
- `JanusAudit.symmetric_stationarity_iff_tensor_zero`

## Portée enregistrée

For open U, a componentwise continuous coefficient C on U, and h satisfying IsVariationTest U h, proves whole-space integrability of variationPair C h. No symmetry of C is required. Support control and local integrability are reused, so the integral is not vacuous through nonintegrability. Lebesgue measure on Fin 4 -\> Real; U may be empty or unbounded. C denotes the coordinate density w+F+-w-F- in (22) under (14), not a metric inner product. No action derivative, metric-path admissibility, boundary analysis, separate field equations or empirical validation. Candidate awaiting compilation and independent reviews; source metadata here overrides legacy top-level 2024 metadata.

For open U and C continuous componentwise and symmetric on U, vanishing integrals over U against every smooth compact symmetric test imply C(x)=0 for every x in U. Uses the scalar fundamental lemma, conversion to the restricted measure, and continuity with positivity of Lebesgue measure on opens. No C=0 or field equation premise. Lebesgue measure on Fin 4 -\> Real; U may be empty or unbounded. C denotes the coordinate density w+F+-w-F- in (22) under (14), not a metric inner product. No action derivative, metric-path admissibility, boundary analysis, separate field equations or empirical validation. Candidate awaiting compilation and independent reviews; source metadata here overrides legacy top-level 2024 metadata.

For arbitrary U, pointwise C=0 on U implies vanishing integral contractions against every admissible test. This direction needs neither openness nor continuity nor symmetry of C. Lebesgue measure on Fin 4 -\> Real; U may be empty or unbounded. C denotes the coordinate density w+F+-w-F- in (22) under (14), not a metric inner product. No action derivative, metric-path admissibility, boundary analysis, separate field equations or empirical validation. Candidate awaiting compilation and independent reviews; source metadata here overrides legacy top-level 2024 metadata.

Equivalence between vanishing integral contractions for all IsVariationTest U h and C=0 everywhere on U, assuming only openness of U and componentwise continuity and symmetry of C on U. The forward conclusion is pointwise, not merely almost everywhere. Lebesgue measure on Fin 4 -\> Real; U may be empty or unbounded. C denotes the coordinate density w+F+-w-F- in (22) under (14), not a metric inner product. No action derivative, metric-path admissibility, boundary analysis, separate field equations or empirical validation. Candidate awaiting compilation and independent reviews; source metadata here overrides legacy top-level 2024 metadata.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.LinkedVariationTests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
Conditional localization for Petit--D'Agostini, ASS 357:67 (2015),
DOI 10.1007/s10509-015-2250-6, PDF p.5 (14), p.6 (22)--(23).
Source SHA256 afc8a4e11a87c30b3813998788f8623efbd96f1b5969d72d710be7a67bcab508.
The coefficient C represents the density w+ F+ - w- F- in a common chart.
We use standard product Lebesgue measure on Fin 4 -> Real, and continuity
and symmetry only on the open set U. No condition is imposed outside U.
Stationarity against all IsVariationTest tests is a premise. Its derivation
from the action, the admissibility of metric paths and separate field equations
are not established by this module. The localization theorem is audit-derived.
-/

namespace JanusAudit

open MeasureTheory Function
open scoped BigOperators

/-- Each admissible contraction is genuinely integrable, including on unbounded U. -/
theorem variationPair_integrable_of_continuousOn (U : Set VariationPoint)
    (hU : IsOpen U) (C : VariationPoint → VariationTensor)
    (hC : ∀ a b, ContinuousOn (fun x => C x a b) U)
    (h : VariationPoint → VariationTensor) (ht : IsVariationTest U h) :
    Integrable (fun x => variationPair (C x) (h x)) volume := by
  apply integrable_finset_sum
  intro a _
  apply integrable_finset_sum
  intro b _
  have hs : tsupport (fun x => h x a b) ⊆ tsupport h := by
    apply closure_mono
    intro x hx
    apply mem_support.mpr
    intro hz
    exact (mem_support.mp hx) (by simp [hz])
  have hc : HasCompactSupport (fun x => h x a b) :=
    ht.2.2.1.of_isClosed_subset isClosed_closure hs
  have hi := scalar_test_integrable U volume (fun x => C x a b)
    (fun x => h x a b) ((hC a b).locallyIntegrableOn hU.measurableSet)
    (ht.2.1 a b).continuous hc (hs.trans ht.2.2.2)
  simpa only [mul_comm] using hi

/-- Scalar fundamental lemma plus continuity upgrades stationarity to pointwise nullity. -/
theorem tensor_zero_of_symmetric_stationarity (U : Set VariationPoint)
    (hU : IsOpen U) (C : VariationPoint → VariationTensor)
    (hcont : ∀ a b, ContinuousOn (fun x => C x a b) U)
    (hsym : ∀ x ∈ U, ∀ a b, C x a b = C x b a)
    (hstationary : ∀ h, IsVariationTest U h →
      (∫ x in U, variationPair (C x) (h x)) = 0) :
    ∀ x ∈ U, C x = 0 := by
  have hcomponent : ∀ a b, ∀ x ∈ U, C x a b = 0 := by
    intro a b
    have hae : ∀ᵐ x ∂volume, x ∈ U → C x a b = 0 :=
      hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hcont a b).locallyIntegrableOn hU.measurableSet)
        (by
          intro φ hφ hc hs
          simpa only [smul_eq_mul] using
            scalar_tests_on_univ_of_symmetric_stationarity U volume C hsym
              hstationary a b φ hφ hc hs)
    have hrestricted : (fun x => C x a b) =ᵐ[volume.restrict U] (fun _ => 0) :=
      (ae_restrict_iff' hU.measurableSet).2 hae
    exact Measure.eqOn_open_of_ae_eq hrestricted hU (hcont a b) continuousOn_const
  intro x hx
  funext a b
  exact hcomponent a b x hx

/-- Pointwise nullity suffices for every test; no converse hypotheses are hidden here. -/
theorem symmetric_stationarity_of_tensor_zero (U : Set VariationPoint)
    (C : VariationPoint → VariationTensor) (hzero : ∀ x ∈ U, C x = 0) :
    ∀ h, IsVariationTest U h → (∫ x in U, variationPair (C x) (h x)) = 0 := by
  intro h _
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  simp [hzero x hx, variationPair]

/-- Exact localization equivalence under Lebesgue measure, on any open U in R4. -/
theorem symmetric_stationarity_iff_tensor_zero (U : Set VariationPoint)
    (hU : IsOpen U) (C : VariationPoint → VariationTensor)
    (hcont : ∀ a b, ContinuousOn (fun x => C x a b) U)
    (hsym : ∀ x ∈ U, ∀ a b, C x a b = C x b a) :
    (∀ h, IsVariationTest U h → (∫ x in U, variationPair (C x) (h x)) = 0) ↔
      ∀ x ∈ U, C x = 0 :=
  ⟨tensor_zero_of_symmetric_stationarity U hU C hcont hsym,
    symmetric_stationarity_of_tensor_zero U C⟩

end JanusAudit
````
