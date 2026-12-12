# Montmory/CollatzFarey — source et preuves en Markdown

[Source Lean](CollatzFarey.lean) · [Formules et portée](../../docs/montmory-riemann.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `ae11ac74d1458c066de845371a0d2ac3a21159fc503de2bd1dfbe1da0f365339`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `CollatzFarey.denominator_bound`
- `CollatzFarey.denominator_identity`
- `CollatzFarey.numerator_bound`
- `CollatzFarey.numerator_identity`
- `CollatzFarey.selected_interval_bound`

## Portée enregistrée

Elementary twin-prime series convergence and tail bounds, integer series identities, Collatz/Farey arithmetic and projection obstructions. No proof of RH, Hardy–Littlewood, infinitude of twin primes, global Collatz convergence or cryptanalytic speedup.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Arithmetic only. This file does not formalize Collatz trajectories, logarithm
enclosures or the imported Rozier--Terracol result. Positive integer coordinates
are the sole hypotheses connecting k,s to a Farey interval.
-/

namespace CollatzFarey

theorem numerator_identity (p q r t k s : ℤ) (h : r*q - p*t = 1) :
    p*(r*s-t*k) + r*(q*k-p*s) = k := by
  calc
    p*(r*s-t*k) + r*(q*k-p*s) = k*(r*q-p*t) := by ring
    _ = k := by rw [h]; ring

theorem denominator_identity (p q r t k s : ℤ) (h : r*q - p*t = 1) :
    q*(r*s-t*k) + t*(q*k-p*s) = s := by
  calc
    q*(r*s-t*k) + t*(q*k-p*s) = s*(r*q-p*t) := by ring
    _ = s := by rw [h]; ring

theorem numerator_bound (p q r t k s : ℤ) (h : r*q - p*t = 1)
    (hp : 0 ≤ p) (hr : 0 ≤ r)
    (ha : 1 ≤ r*s-t*k) (hb : 1 ≤ q*k-p*s) : p+r ≤ k := by
  have hx := numerator_identity p q r t k s h
  have hy := mul_nonneg hp (sub_nonneg.mpr ha)
  have hz := mul_nonneg hr (sub_nonneg.mpr hb)
  nlinarith

theorem denominator_bound (p q r t k s : ℤ) (h : r*q - p*t = 1)
    (hq : 0 ≤ q) (ht : 0 ≤ t)
    (ha : 1 ≤ r*s-t*k) (hb : 1 ≤ q*k-p*s) : q+t ≤ s := by
  have hx := denominator_identity p q r t k s h
  have hy := mul_nonneg hq (sub_nonneg.mpr ha)
  have hz := mul_nonneg ht (sub_nonneg.mpr hb)
  nlinarith

theorem selected_interval_bound (k s : ℤ)
    (ha : 1 ≤ 630138897*s-397573379*k)
    (hb : 1 ≤ 6189245291*k-9809721694*s) :
    10439860591 ≤ k ∧ 6586818670 ≤ s := by
  constructor
  · exact numerator_bound 9809721694 6189245291 630138897 397573379 k s
      (by norm_num) (by norm_num) (by norm_num) ha hb
  · exact denominator_bound 9809721694 6189245291 630138897 397573379 k s
      (by norm_num) (by norm_num) (by norm_num) ha hb

end CollatzFarey
````
