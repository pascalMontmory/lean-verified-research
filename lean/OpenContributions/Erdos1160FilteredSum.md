# OpenContributions/Erdos1160FilteredSum — source et preuves en Markdown

[Source Lean](Erdos1160FilteredSum.lean) · [Formules et portée](../../docs/open-contributions.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `2ec15dd455664d15c99e0c6ae877c77615e473b60e39199782054f5286167969`.
- Déclarations de ce fichier dans le catalogue : **1**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `OpenContributions.erdos1160_filtered_sum`

## Portée enregistrée

For every f : Nat -\> Nat and m \>= 3, exact three-term evaluation of the filtered sum from reduction Erdos1160.erdos\_1160.variants.sum.R1.H1.R2.H2.R1.H1. No estimate on group counts, no eventual inequality, no verification of the full reduction chain, no site acceptance. Candidate pending fresh common build and two independent reviews.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
Exact finite-sum reformulation for the selected reduction of Erdos problem 1160.
Source: src-oc-e1160-selection, step
Erdos1160.erdos_1160.variants.sum.R1.H1.R2.H2.R1.H1.
The weight f is arbitrary; no group-count estimate is asserted.
The assumption 3 <= m is essential for this formula with natural subtraction.
-/

open scoped BigOperators

namespace OpenContributions

theorem erdos1160_filtered_sum (f : ℕ → ℕ) (m : ℕ) (hm : 3 ≤ m) :
    (∑ n in (Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter
      (fun n => 2 ^ (m - 3) ∣ n), f n) =
    f (5 * 2 ^ (m - 3)) + f (6 * 2 ^ (m - 3)) + f (7 * 2 ^ (m - 3)) := by
  have triples (d : ℕ) (hd : 0 < d) :
      (Finset.Ico (4 * d + 1) (8 * d)).filter (fun n => d ∣ n) =
        {5 * d, 6 * d, 7 * d} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hl, hu⟩, ⟨k, rfl⟩⟩
      have hklo : 5 ≤ k := by nlinarith
      have hkhi : k ≤ 7 := by nlinarith
      have hk : k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk with rfl | rfl | rfl <;> omega
    · intro hn
      rcases hn with rfl | rfl | rfl
      · exact ⟨⟨by omega, by omega⟩, ⟨5, by omega⟩⟩
      · exact ⟨⟨by omega, by omega⟩, ⟨6, by omega⟩⟩
      · exact ⟨⟨by omega, by omega⟩, ⟨7, by omega⟩⟩
  have hd : 0 < (2 : ℕ) ^ (m - 3) := pow_pos (by decide) _
  have hlow : (2 : ℕ) ^ (m - 1) = 4 * 2 ^ (m - 3) := by
    have he : m - 1 = (m - 3) + 2 := by omega
    rw [he, pow_add]
    omega
  have hupp : (2 : ℕ) ^ m = 8 * 2 ^ (m - 3) := by
    have he : m = (m - 3) + 3 := by omega
    conv_lhs => rw [he, pow_add]
    omega
  rw [hlow, hupp, triples _ hd]
  have h56 : 5 * 2 ^ (m - 3) ≠ 6 * 2 ^ (m - 3) := by omega
  have h57 : 5 * 2 ^ (m - 3) ≠ 7 * 2 ^ (m - 3) := by omega
  have h67 : 6 * 2 ^ (m - 3) ≠ 7 * 2 ^ (m - 3) := by omega
  simp [h56, h57, h67, add_assoc]

end OpenContributions
````
