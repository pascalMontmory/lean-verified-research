# EnincaMath/PositiveWeightControl — source et preuves en Markdown

[Source Lean](PositiveWeightControl.lean) · [Formules et portée](../../docs/enincamath.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `4030b8734aace470679fb443cf97b1b31020c745d9a4e3b8f82da8046b6afd6e`.
- Déclarations de ce fichier dans le catalogue : **2**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `EnincaMath.positive_weight_log_control`
- `EnincaMath.positive_weight_multiplicative_control`

## Portée enregistrée

For Q : real -\> real, u,v real and beta\>=0, J=\[min(u,v),max(u,v)\], assume Q\>0 and ContinuousOn Q J, DifferentiableAt Q x only for x in the open interior, and abs(deriv Q x / Q x)\<=beta there. Proves abs(log(Q(v)/Q(u)))\<=beta\*abs(v-u) by the two scalar Mathlib mean-value bounds. No endpoint derivative, normalization or physical hypothesis; includes u=v, beta=0 and both endpoint orders.

For Q : real -\> real, u,v real and beta\>=0, J=\[min(u,v),max(u,v)\], assume Q\>0 and ContinuousOn Q J, DifferentiableAt Q x only for x in the open interior, and abs(deriv Q x / Q x)\<=beta there. Proves the logarithmic bound together with exp(-beta\*abs(v-u))\<=Q(v)/Q(u)\<=exp(beta\*abs(v-u)). Reuses positive\_weight\_log\_control and the positive-argument log/exp equivalences. Same regularity and degenerate cases; excludes W1a, approximation by 1 and empirical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
EM-005-M2/W1. Internal mathematical derivation, not a physical publication.
Source: docs/programs/enincamath/EM-005-positive-weight-contract-v2.md,
W0-W1 (lines 40-94), and EM-005-M2-W1-reproducibility-v1.md:43-108,
at base 91dd3feee5f79d73ac36bf9efa4d681cec041751.
Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac: reuse the two scalar
mean-value bounds and the logarithmic rules; no endpoint derivative is needed.
The closed segment may be a singleton, beta may be zero, and either order of
u and v is allowed. No normalization, physical hypothesis, or W1a is included.
-/

open Set

namespace EnincaMath

/-- W1, logarithmic bound under exactly the regularity of contract v2. -/
theorem positive_weight_log_control
    (Q : ℝ → ℝ) (u v β : ℝ)
    (hβ : 0 ≤ β)
    (hpos : ∀ x ∈ Icc (min u v) (max u v), 0 < Q x)
    (hcont : ContinuousOn Q (Icc (min u v) (max u v)))
    (hdiff : ∀ x ∈ Ioo (min u v) (max u v), DifferentiableAt ℝ Q x)
    (hbound : ∀ x ∈ Ioo (min u v) (max u v), |deriv Q x / Q x| ≤ β) :
    |Real.log (Q v / Q u)| ≤ β * |v - u| := by
  have hu : u ∈ Icc (min u v) (max u v) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hv : v ∈ Icc (min u v) (max u v) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hLc : ContinuousOn (fun x => Real.log (Q x)) (Icc (min u v) (max u v)) :=
    hcont.log (fun x hx => ne_of_gt (hpos x hx))
  have hLd : ∀ x ∈ Ioo (min u v) (max u v),
      HasDerivAt (fun y => Real.log (Q y)) (deriv Q x / Q x) x := by
    intro x hx
    exact (hdiff x hx).hasDerivAt.log (ne_of_gt (hpos x ⟨hx.1.le, hx.2.le⟩))
  have hLD : DifferentiableOn ℝ (fun x => Real.log (Q x))
      (interior (Icc (min u v) (max u v))) := by
    rw [interior_Icc]
    exact fun x hx => (hLd x hx).differentiableAt.differentiableWithinAt
  have hlo : ∀ x ∈ interior (Icc (min u v) (max u v)),
      -β ≤ deriv (fun y => Real.log (Q y)) x := by
    rw [interior_Icc]
    intro x hx
    rw [(hLd x hx).deriv]
    exact (abs_le.mp (hbound x hx)).1
  have hhi : ∀ x ∈ interior (Icc (min u v) (max u v)),
      deriv (fun y => Real.log (Q y)) x ≤ β := by
    rw [interior_Icc]
    intro x hx
    rw [(hLd x hx).deriv]
    exact (abs_le.mp (hbound x hx)).2
  have hlower := (convex_Icc (min u v) (max u v)).mul_sub_le_image_sub_of_le_deriv
    hLc hLD hlo
  have hupper := (convex_Icc (min u v) (max u v)).image_sub_le_mul_sub_of_deriv_le
    hLc hLD hhi
  rw [Real.log_div (ne_of_gt (hpos v hv)) (ne_of_gt (hpos u hu))]
  have hscale : 0 ≤ β * |v - u| := mul_nonneg hβ (abs_nonneg _)
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hscale ⊢
    have hlow := hlower u hu v hv huv
    have hupp := hupper u hu v hv huv
    exact abs_le.mpr ⟨by linarith, hupp⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hvu)] at hscale ⊢
    have hlow := hlower v hv u hu hvu
    have hupp := hupper v hv u hu hvu
    apply abs_le.mpr
    constructor <;> linarith

/-- W1: logarithmic and multiplicative control, with no endpoint derivative. -/
theorem positive_weight_multiplicative_control
    (Q : ℝ → ℝ) (u v β : ℝ)
    (hβ : 0 ≤ β)
    (hpos : ∀ x ∈ Icc (min u v) (max u v), 0 < Q x)
    (hcont : ContinuousOn Q (Icc (min u v) (max u v)))
    (hdiff : ∀ x ∈ Ioo (min u v) (max u v), DifferentiableAt ℝ Q x)
    (hbound : ∀ x ∈ Ioo (min u v) (max u v), |deriv Q x / Q x| ≤ β) :
    |Real.log (Q v / Q u)| ≤ β * |v - u| ∧
      Real.exp (-(β * |v - u|)) ≤ Q v / Q u ∧
      Q v / Q u ≤ Real.exp (β * |v - u|) := by
  have hu : 0 < Q u := hpos u ⟨min_le_left _ _, le_max_left _ _⟩
  have hv : 0 < Q v := hpos v ⟨min_le_right _ _, le_max_right _ _⟩
  have hlog := positive_weight_log_control Q u v β hβ hpos hcont hdiff hbound
  exact ⟨hlog, (Real.le_log_iff_exp_le (div_pos hv hu)).mp (abs_le.mp hlog).1,
    (Real.log_le_iff_le_exp (div_pos hv hu)).mp (abs_le.mp hlog).2⟩

end EnincaMath
````
