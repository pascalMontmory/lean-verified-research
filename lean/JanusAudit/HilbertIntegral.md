# JanusAudit/HilbertIntegral — source et preuves en Markdown

[Source Lean](HilbertIntegral.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `da8de4ee2ac70188783eb4a640df018fceb11f51d1bf739cf8b233f1bffcc093`.
- Déclarations de ce fichier dans le catalogue : **4**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.hilbert_density_hasDerivAt`
- `JanusAudit.hilbert_material_integral_hasDerivAt`
- `JanusAudit.hilbert_density_hasDerivAt_param`
- `JanusAudit.hilbert_material_integral_of_deriv_bound`

## Portée enregistrée

Pointwise derivative of mu(N+tH)L(N+tH) equals -mu(N)/2 times the ordered-pair contraction of the constructed Hilbert representative with H. Finite real matrices, det N != 0, H symmetric, actual material derivative ell(H) in this direction and linear ell. No assumed density derivative. N symmetry and Lorentz signature required only for physical interpretation. No action or conservation conclusion.

Directional first variation of one fixed-domain material integral without metric derivatives; derives integrability of V and HasDerivAt A (integral V) 0. Assumes a.e. det N != 0 and symmetric H, a common linear material differential ell giving all symmetric directional derivatives, eventual ae strong measurability of density, integrable density at zero, ae strong measurability of V, common positive radius and integrable spatial Lipschitz bound for density on that radius. Does not assume the interchange. No full action, field-space Frechet derivative, uniform Lorentz admissibility, crossed variations, matter equations or separate conservation. The common differential is an explicit premise; its existence is not inferred from unrelated directional derivatives.

Translated local material-density derivative at arbitrary parameter t. Finite real N,H, symmetric H, det(N+tH) != 0, actual directional derivative of L at N+tH in direction H. Derives density derivative via translation and the local volume-product theorem; no complete density derivative premise. No integral or physical signature conclusion.

First variation of one fixed-measure material integral without metric derivatives. On a common ball of positive radius, a.e. x: all affine matrices N(x)+tH(x) invertible, H symmetric, one linear differential ell(t,x) gives all symmetric material directional derivatives at that matrix. Assumes eventual ae strong measurability of density, integrable density at zero, ae strong measurability of constructed D(0), and integrable bound of norm D(t,x) uniform in t. Proves all density derivatives, then derives the integral derivative and integrability of D(0) via Mathlib dominated differentiation. No Lipschitz or interchange conclusion assumed. Uniform admissibility, measurability and bound are premises; no compact-domain derivation, Lorentz signature, full action, crossed terms, conservation or empirical conclusion.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.HilbertComponents
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
EPJC 84:1226 (2024), p.14 (80), p.15 (81),(84).
First variation of ONE material integral along N(x) + t H(x), where N is
the inverse metric. L(x,M) has no metric-derivative arguments; all material
variables, their jets, the second metric, the domain and reference measure
are fixed. This is a conditional directional derivative, not the full action.
The uniform-in-x Lipschitz radius and integrable bound justify exchanging
derivative and integral. Neither that exchange nor stationarity is a premise.
-/

namespace JanusAudit

open MeasureTheory Filter Metric
open scoped Topology

/-- Density derivative with the existing ordered-pair Hilbert representative.
Only the material derivative in the selected symmetric direction is required.
For a common representative in all directions, ell must be the common material
differential, as in hilbert_material_tensor_unique. -/
theorem hilbert_density_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (N H : Matrix n n ℝ) (hN : N.det ≠ 0) (hH : H.transpose = H)
    (L : Matrix n n ℝ → ℝ) (ell : (Matrix n n ℝ) →ₗ[ℝ] ℝ)
    (hL : HasDerivAt (fun t : ℝ => L (N + t • H)) (ell H) 0) :
    HasDerivAt (fun t : ℝ => hilbertVolume (N + t • H) * L (N + t • H))
      (-hilbertVolume N / 2 * hilbertPair (hilbertTensor N L ell) H) 0 := by
  convert (hilbert_volume_hasDerivAt N H hN).mul hL using 1
  simp only [zero_smul, add_zero]
  rw [hilbert_trace_eq_pair _ _ hH, hilbert_linear_representation ell H hH]
  simp only [hilbertPair, hilbertTensor, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- Material integrand in a fixed coordinate measure. Its volume factor varies. -/
noncomputable def hilbertMaterialDensity {X n : Type*} [Fintype n] [DecidableEq n]
    (N H : X → Matrix n n ℝ) (L : X → Matrix n n ℝ → ℝ) (t : ℝ) (x : X) : ℝ :=
  hilbertVolume (N x + t • H x) * L x (N x + t • H x)

/-- Proposed first-variation density, constructed from the local representative. -/
noncomputable def hilbertMaterialVariation {X n : Type*} [Fintype n] [DecidableEq n]
    (N H : X → Matrix n n ℝ) (L : X → Matrix n n ℝ → ℝ)
    (ell : X → (Matrix n n ℝ) →ₗ[ℝ] ℝ) (x : X) : ℝ :=
  -hilbertVolume (N x) / 2 * hilbertPair (hilbertTensor (N x) (L x) (ell x)) (H x)

/-- Differentiation under the material integral, with explicit analytic premises.
The bound is on the density as a function of t on a COMMON ball, not a pointwise
choice of radii. Measurability and integrability are not inferred from notation.
For the coordinate application use X = (Fin 4 → ℝ), n = Fin 4 and a fixed
restriction of Lebesgue measure. No spacetime covariance or boundary argument
is asserted. -/
theorem hilbert_material_integral_hasDerivAt
    {X n : Type*} [MeasurableSpace X] [Fintype n] [DecidableEq n]
    (ν : Measure X) (N H : X → Matrix n n ℝ)
    (L : X → Matrix n n ℝ → ℝ) (ell : X → (Matrix n n ℝ) →ₗ[ℝ] ℝ)
    (ε : ℝ) (hε : 0 < ε) (bound : X → ℝ)
    (hN : ∀ᵐ x ∂ν, (N x).det ≠ 0)
    (hH : ∀ᵐ x ∂ν, (H x).transpose = H x)
    (hL : ∀ᵐ x ∂ν, ∀ K : Matrix n n ℝ, K.transpose = K →
      HasDerivAt (fun t : ℝ => L x (N x + t • K)) (ell x K) 0)
    (hmeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (hilbertMaterialDensity N H L t) ν)
    (hint : Integrable (hilbertMaterialDensity N H L 0) ν)
    (hvmeas : AEStronglyMeasurable (hilbertMaterialVariation N H L ell) ν)
    (hlip : ∀ᵐ x ∂ν, LipschitzOnWith (Real.nnabs (bound x))
      (fun t : ℝ => hilbertMaterialDensity N H L t x) (ball 0 ε))
    (hbound : Integrable bound ν) :
    Integrable (hilbertMaterialVariation N H L ell) ν ∧
    HasDerivAt (fun t : ℝ => ∫ x, hilbertMaterialDensity N H L t x ∂ν)
      (∫ x, hilbertMaterialVariation N H L ell x ∂ν) 0 := by
  apply hasDerivAt_integral_of_dominated_loc_of_lip hε hmeas hint hvmeas hlip hbound
  filter_upwards [hN, hH, hL] with x hxN hxH hxL
  exact hilbert_density_hasDerivAt (N x) (H x) hxN hxH (L x) (ell x) (hxL (H x) hxH)

/-- Translate the local density calculation to any parameter on the affine path.
The derivative premise concerns L alone at the translated matrix. -/
theorem hilbert_density_hasDerivAt_param {n : Type*} [Fintype n] [DecidableEq n]
    (N H : Matrix n n ℝ) (t : ℝ) (hN : (N + t • H).det ≠ 0)
    (hH : H.transpose = H) (L : Matrix n n ℝ → ℝ)
    (ell : (Matrix n n ℝ) →ₗ[ℝ] ℝ)
    (hL : HasDerivAt (fun s : ℝ => L ((N + t • H) + s • H)) (ell H) 0) :
    HasDerivAt (fun s : ℝ => hilbertVolume (N + s • H) * L (N + s • H))
      (-hilbertVolume (N + t • H) / 2 *
        hilbertPair (hilbertTensor (N + t • H) L ell) H) t := by
  have hd := hilbert_density_hasDerivAt (N + t • H) H hN hH L ell hL
  have hs := hd.comp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  have he (s : ℝ) : (N + t • H) + (s - t) • H = N + s • H := by
    have hc : t + (s - t) = s := by ring
    rw [add_assoc, ← add_smul, hc]
  simpa only [Function.comp_def, id_eq, he, mul_one] using hs

/-- Sufficient derivative-bound contract for the same material first variation.
All local density derivatives are proved from volume and material derivatives.
The common ball and integrable bound imply the Lipschitz domination inside
Mathlib; the interchange is a conclusion. Uniform admissibility and the bound
are still explicit premises, not consequences of pointwise invertibility. -/
theorem hilbert_material_integral_of_deriv_bound
    {X n : Type*} [MeasurableSpace X] [Fintype n] [DecidableEq n]
    (ν : Measure X) (N H : X → Matrix n n ℝ)
    (L : X → Matrix n n ℝ → ℝ)
    (ell : ℝ → X → (Matrix n n ℝ) →ₗ[ℝ] ℝ)
    (ε : ℝ) (hε : 0 < ε) (bound : X → ℝ)
    (hN : ∀ᵐ x ∂ν, ∀ t ∈ ball (0 : ℝ) ε, (N x + t • H x).det ≠ 0)
    (hH : ∀ᵐ x ∂ν, (H x).transpose = H x)
    (hL : ∀ᵐ x ∂ν, ∀ t ∈ ball (0 : ℝ) ε, ∀ K : Matrix n n ℝ,
      K.transpose = K → HasDerivAt
        (fun s : ℝ => L x ((N x + t • H x) + s • K)) (ell t x K) 0)
    (hmeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (hilbertMaterialDensity N H L t) ν)
    (hint : Integrable (hilbertMaterialDensity N H L 0) ν)
    (hvmeas : AEStronglyMeasurable (hilbertMaterialVariation N H L (ell 0)) ν)
    (hdom : ∀ᵐ x ∂ν, ∀ t ∈ ball (0 : ℝ) ε,
      ‖hilbertMaterialVariation (fun y => N y + t • H y) H L (ell t) x‖ ≤ bound x)
    (hbound : Integrable bound ν) :
    Integrable (hilbertMaterialVariation N H L (ell 0)) ν ∧
    HasDerivAt (fun t : ℝ => ∫ x, hilbertMaterialDensity N H L t x ∂ν)
      (∫ x, hilbertMaterialVariation N H L (ell 0) x ∂ν) 0 := by
  let D := fun t : ℝ => hilbertMaterialVariation (fun y => N y + t • H y) H L (ell t)
  have hdm : AEStronglyMeasurable (D 0) ν := by
    simpa only [D, zero_smul, add_zero] using hvmeas
  have hd : ∀ᵐ x ∂ν, ∀ t ∈ ball (0 : ℝ) ε,
      HasDerivAt (fun s => hilbertMaterialDensity N H L s x) (D t x) t := by
    filter_upwards [hN, hH, hL] with x hxN hxH hxL
    intro t ht
    exact hilbert_density_hasDerivAt_param (N x) (H x) t (hxN t ht) hxH
      (L x) (ell t x) (hxL t ht (H x) hxH)
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := D)
    hε hmeas hint hdm hdom hbound hd
  simpa only [D, zero_smul, add_zero] using result

end JanusAudit
````
