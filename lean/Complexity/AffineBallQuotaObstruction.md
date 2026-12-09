# Complexity/AffineBallQuotaObstruction — source et preuves en Markdown

[Source Lean](AffineBallQuotaObstruction.lean) · [Formules et portée](../../docs/complexity.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `a6b5df157d9daf03233372543a51816a4d8bc1af54639d15e677f3b47ebb8d28`.
- Déclarations de ce fichier dans le catalogue : **1**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `AffineBallQuotaObstruction.quota_pair_forces_midpoint_and_flip`

## Portée enregistrée

Exact finite algebraic identities and obstructions to restricted polynomial identity testing schemes. No proof of P≠NP, VP≠VNP or general circuit lower bounds.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Nat.Defs
import Lean.Elab.Tactic.Omega

/-!
Necessary arithmetic condition for a fiber profile paired by translation.
This file does not formalize Reed--Muller information sets, affine maps, or
the Hamming-threshold classification of the exceptional displacement.
-/

namespace AffineBallQuotaObstruction

/-- If a paired fiber profile has the prescribed two quota values, the pair
must consist of one low and one high fiber, and the high quota must be N/2. -/
theorem quota_pair_forces_midpoint_and_flip
    {α : Type} (N K : ℕ) (low : α → Bool) (shift : α → α)
    (hKpos : 0 < K) (hKlt : K < N)
    (hpair : ∀ x,
      (K + N * (if low x then 1 else 0)) +
        (K + N * (if low (shift x) then 1 else 0)) = 2 * N) :
    ∀ x, 2 * K = N ∧ low (shift x) = !low x := by
  intro x
  have hp := hpair x
  cases h₁ : low x <;> cases h₂ : low (shift x) <;>
    simp [h₁, h₂] at hp <;> simp [h₁, h₂] <;> omega

end AffineBallQuotaObstruction

#print axioms AffineBallQuotaObstruction.quota_pair_forces_midpoint_and_flip
````
