# EnincaMath/PositiveWeightDeviation — source et preuves en Markdown

[Source Lean](PositiveWeightDeviation.lean) · [Formules et portée](../../docs/enincamath.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `8123091be56702ff7ca94e5b0361309ccefe888c5f49da8c938c4d80e208578b`.
- Déclarations de ce fichier dans le catalogue : **1**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `EnincaMath.positive_weight_deviation_control`

## Portée enregistrée

For Q : real -\> real, real u,v,beta with beta\>=0, J=\[min(u,v),max(u,v)\], Q\>0 and ContinuousOn Q J, DifferentiableAt Q and abs(deriv Q / Q)\<=beta only in the open interior: jointly proves abs(Q(v)/Q(u)-1)\<=exp(beta\*abs(v-u))-1 and abs(Q(v)-Q(u))\<=Q(u)\*(exp(beta\*abs(v-u))-1). Direct reuse of W1 and C2. Includes u=v, beta=0 and both endpoint orders. No endpoint derivative, public exponential premise, normalization or physical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaMath.PositiveWeightControl

/-!
EM-005-M2/W1a. Internal corollary of W1, not a physical field equation.
Source: docs/programs/enincamath/EM-005-positive-weight-contract-v2.md,
sections W0-W1a, and EM-005-M2-W1-support-consolidation-v1.md, section C2,
at base 684aa1b4be883603ebfaff207131582d72fe4987.
Reuse W1 and Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac.
No endpoint derivative, normalization, or exponential bound is a premise.
-/

open Set

namespace EnincaMath

/-- W1a: relative and absolute deviation, under the unchanged W0 hypotheses. -/
theorem positive_weight_deviation_control
    (Q : ℝ → ℝ) (u v β : ℝ)
    (hβ : 0 ≤ β)
    (hpos : ∀ x ∈ Icc (min u v) (max u v), 0 < Q x)
    (hcont : ContinuousOn Q (Icc (min u v) (max u v)))
    (hdiff : ∀ x ∈ Ioo (min u v) (max u v), DifferentiableAt ℝ Q x)
    (hbound : ∀ x ∈ Ioo (min u v) (max u v), |deriv Q x / Q x| ≤ β) :
    |Q v / Q u - 1| ≤ Real.exp (β * |v - u|) - 1 ∧
      |Q v - Q u| ≤ Q u * (Real.exp (β * |v - u|) - 1) := by
  have hu : 0 < Q u := hpos u ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨_, hlo, hhi⟩ :=
    positive_weight_multiplicative_control Q u v β hβ hpos hcont hdiff hbound
  have hplus := Real.add_one_le_exp (β * |v - u|)
  have hminus := Real.add_one_le_exp (-(β * |v - u|))
  have hr : |Q v / Q u - 1| ≤ Real.exp (β * |v - u|) - 1 := by
    apply abs_le.mpr
    constructor <;> linarith
  refine ⟨hr, ?_⟩
  rw [div_sub_one (ne_of_gt hu), abs_div, abs_of_pos hu] at hr
  simpa [mul_comm] using (div_le_iff hu).mp hr

end EnincaMath
````
