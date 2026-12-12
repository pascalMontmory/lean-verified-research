# Montmory/ProjectionArithmetic — source et preuves en Markdown

[Source Lean](ProjectionArithmetic.lean) · [Formules et portée](../../docs/montmory-riemann.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `24bc5a82c62a977d6bc5daa0f0c2dfade665f5f3bcf6ab5a97b85f5dab28733d`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `ProjectionArithmetic.bezout_projection_zero`
- `ProjectionArithmetic.doubling_invariant`
- `ProjectionArithmetic.final_interval_unique`

## Portée enregistrée

Elementary twin-prime series convergence and tail bounds, integer series identities, Collatz/Farey arithmetic and projection obstructions. No proof of RH, Hardy–Littlewood, infinitude of twin primes, global Collatz convergence or cryptanalytic speedup.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Arithmetic lemmas only. No elliptic curve, primality of secp256k1's
order, generic-group bound, probability model or oracle implementation
is formalized in this file. -/

namespace ProjectionArithmetic

-- If the image c of a generator satisfies n*c=0 modulo m and n,m have
-- a Bezout certificate, c is zero modulo m.
theorem bezout_projection_zero (n m c a b : ℤ)
    (hbez : a*n + b*m = 1) (h : m ∣ n*c) : m ∣ c := by
  obtain ⟨t, ht⟩ := h
  refine ⟨a*t + b*c, ?_⟩
  calc
    c = (a*n + b*m)*c := by rw [hbez]; ring
    _ = a*(n*c) + b*(m*c) := by ring
    _ = m*(a*t + b*c) := by rw [ht]; ring

-- The binary-oracle invariant is preserved by one doubling step.
theorem doubling_invariant (scale d n B r digit : ℤ)
    (h : scale*d = n*B + r) :
    (2*scale)*d = n*(2*B + digit) + (2*r - n*digit) := by
  nlinarith [h]

-- At scale>n, the final oracle invariant pins d to an interval of
-- width <1. This establishes uniqueness, not an oracle construction.
theorem final_interval_unique (scale n B d e r t : ℤ)
    (hscale : n < scale) (hr : 0 ≤ r) (hrn : r < n)
    (ht : 0 ≤ t) (htn : t < n)
    (hd : scale*d = n*B + r) (he : scale*e = n*B + t) : d = e := by
  have hn : 0 < n := lt_of_le_of_lt hr hrn
  have hs : 0 < scale := lt_trans hn hscale
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgap : d + 1 ≤ e := hlt
    have hmul := mul_nonneg (le_of_lt hs) (sub_nonneg.mpr hgap)
    nlinarith
  · have hgap : e + 1 ≤ d := hgt
    have hmul := mul_nonneg (le_of_lt hs) (sub_nonneg.mpr hgap)
    nlinarith

end ProjectionArithmetic
````
