# Complexity/CenteredVersatileLift — source et preuves en Markdown

[Source Lean](CenteredVersatileLift.lean) · [Formules et portée](../../docs/complexity.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `d3aa668ae5009235ed220796767709852c37621ce89dd5e6f5fa071c89801440`.
- Déclarations de ce fichier dans le catalogue : **6**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `CenteredVersatileLift.balanced_zero_count`
- `CenteredVersatileLift.centered_sign_covariance_factor`
- `CenteredVersatileLift.centered_sign_high`
- `CenteredVersatileLift.centered_sign_low`
- `CenteredVersatileLift.high_fiber_phase_mean`
- `CenteredVersatileLift.low_fiber_phase_mean`

## Portée enregistrée

Exact finite algebraic identities and obstructions to restricted polynomial identity testing schemes. No proof of P≠NP, VP≠VNP or general circuit lower bounds.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Exact rational arithmetic for the proposed centered lift to a versatile
Boolean function. This file checks the prescribed fiber counts and the
sign/covariance factors only. It does not construct an interpolation set,
prove matroid feasibility, or apply the correlation theorem.
-/

namespace CenteredVersatileLift

/-- The two prescribed zero-counts sum to exactly half the lifted cube. -/
theorem balanced_zero_count (N K : ℝ) :
    (N - K) * (N + K) + K * K = N * N := by
  ring

/-- On a low-threshold input, the prescribed fiber has phase mean `K/N`. -/
theorem low_fiber_phase_mean {N K : ℝ} (hN : N ≠ 0) :
    (N + K) / N - 1 = K / N := by
  field_simp [hN]

/-- On a high-threshold input, the prescribed fiber has phase mean `K/N - 1`. -/
theorem high_fiber_phase_mean :
    ∀ (N K : ℝ), K / N - 1 = -(1 - K / N) := by
  intro N K
  ring

/-- The two target conditional means equal the centered threshold sign. -/
theorem centered_sign_low (p : ℝ) :
    ((1 : ℝ) - (1 - 2 * p)) / 2 = p := by
  ring

theorem centered_sign_high (p : ℝ) :
    ((-1 : ℝ) - (1 - 2 * p)) / 2 = -(1 - p) := by
  ring

/-- Sign covariance is four times bit covariance; the lift introduces 1/2. -/
theorem centered_sign_covariance_factor (meanT meanQ productMean : ℝ) :
    (productMean - meanT * meanQ) / 2 =
      2 * (((1 - meanT - meanQ + productMean) / 4) -
        ((1 - meanT) / 2) * ((1 - meanQ) / 2)) := by
  ring

end CenteredVersatileLift

#print axioms CenteredVersatileLift.balanced_zero_count
#print axioms CenteredVersatileLift.low_fiber_phase_mean
#print axioms CenteredVersatileLift.high_fiber_phase_mean
#print axioms CenteredVersatileLift.centered_sign_low
#print axioms CenteredVersatileLift.centered_sign_high
#print axioms CenteredVersatileLift.centered_sign_covariance_factor
````
