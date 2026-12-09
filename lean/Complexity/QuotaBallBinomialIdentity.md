# Complexity/QuotaBallBinomialIdentity — source et preuves en Markdown

[Source Lean](QuotaBallBinomialIdentity.lean) · [Formules et portée](../../docs/complexity.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `2945680c1d53f46e2a71aa2b8bffc07b54c0405ba2465c74f9e2996b86776af6`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `QuotaBallBinomialIdentity.V_next_row`
- `QuotaBallBinomialIdentity.V_succ`
- `QuotaBallBinomialIdentity.V_zero`
- `QuotaBallBinomialIdentity.weightedSquare`
- `QuotaBallBinomialIdentity.weightedVolume`

## Portée enregistrée

Exact finite algebraic identities and obstructions to restricted polynomial identity testing schemes. No proof of P≠NP, VP≠VNP or general circuit lower bounds.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Nat.Choose.Sum

open Finset BigOperators

namespace QuotaBallBinomialIdentity

def V (s r : ℕ) : ℕ := ∑ i ∈ Finset.range (r + 1), Nat.choose s i

theorem V_zero (s : ℕ) : V s 0 = 1 := by
  simp [V]

theorem V_succ (s r : ℕ) : V s (r + 1) = V s r + Nat.choose s (r + 1) := by
  unfold V
  rw [Finset.sum_range_succ]

theorem V_next_row (s r : ℕ) :
    V (s + 1) (r + 1) = V s (r + 1) + V s r := by
  induction r with
  | zero =>
      simp [V, Finset.sum_range_succ, Nat.choose_one_right]
      ring
  | succ r ih =>
      calc
        V (s + 1) (r + 2) = V (s + 1) (r + 1) + Nat.choose (s + 1) (r + 2) :=
          V_succ (s + 1) (r + 1)
        _ = (V s (r + 1) + V s r) + Nat.choose (s + 1) (r + 2) := by rw [ih]
        _ = V s (r + 2) + V s (r + 1) := by
          rw [V_succ s (r + 1), V_succ s r, Nat.choose_succ_succ']
          ring

theorem weightedVolume (s R : ℕ) :
    (∑ m ∈ Finset.range (R + 1), Nat.choose (s + 1) (m + 1) * V s m) =
      V s R * V s (R + 1) := by
  induction R with
  | zero =>
      simp [V, Finset.sum_range_succ]
      ring
  | succ R ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ']
      have h1 := V_succ s R
      have h2 : V s (R + 2) = V s (R + 1) + Nat.choose s (R + 2) := by
        simpa [Nat.add_assoc] using V_succ s (R + 1)
      rw [h2, h1]
      ring

theorem weightedSquare (s R : ℕ) :
    (∑ j ∈ Finset.range (R + 1), Nat.choose s j * V (s + 1) j) =
      V s R * V s R := by
  induction R with
  | zero =>
      simp [V]
  | succ R ih =>
      have hrow := V_next_row s R
      have hv := V_succ s R
      rw [Finset.sum_range_succ, ih, hrow, hv]
      ring

#print axioms V_zero
#print axioms V_succ
#print axioms V_next_row
#print axioms weightedVolume
#print axioms weightedSquare

end QuotaBallBinomialIdentity
````
