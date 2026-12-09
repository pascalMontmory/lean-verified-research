# JanusAudit/Acceleration — source et preuves en Markdown

[Source Lean](Acceleration.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `c6ee6ff7581418c473789296170c94494c45b8f577bc5358abfed420ce66ef72`.
- Déclarations de ce fichier dans le catalogue : **2**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.acceleration_sign`
- `JanusAudit.acceleration_zero`

## Portée enregistrée

Conditional sign and vanishing consequences of (96a), assuming a\>0,G\>0,c\>0 and the printed scalar equation. acc represents a second derivative value; the ODE itself and existence of its solutions are not derived.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
Source: Petit et al., EPJC 84:1226 (2024), p. 16, equation (96a).
This checks the sign implication stated below (96a), conditional on that ODE.
The variable acc denotes the second derivative value at a fixed point.
The derivation of the ODE and existence of a global solution are NOT proved.
-/

namespace JanusAudit

theorem acceleration_sign (a acc G c E : ℝ)
    (ha : 0 < a) (hG : 0 < G) (hc : 0 < c)
    (hODE : a ^ 2 * acc = -(4 * Real.pi * G / c ^ 2) * E) :
    (0 < acc ↔ E < 0) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hcoeff : 0 < 4 * Real.pi * G / c ^ 2 := by positivity
  constructor
  · intro hacc
    have hproduct : 0 < a ^ 2 * acc := mul_pos ha2 hacc
    have hnegative : (4 * Real.pi * G / c ^ 2) * E < 0 := by nlinarith [hODE]
    by_contra hnot
    have hE : 0 ≤ E := le_of_not_gt hnot
    have hnonneg := mul_nonneg (le_of_lt hcoeff) hE
    exact not_lt_of_ge hnonneg hnegative
  · intro hE
    have hnegative : (4 * Real.pi * G / c ^ 2) * E < 0 :=
      mul_neg_of_pos_of_neg hcoeff hE
    have hproduct : 0 < a ^ 2 * acc := by nlinarith [hODE]
    exact (mul_pos_iff_of_pos_left ha2).mp hproduct

theorem acceleration_zero (a acc G c E : ℝ)
    (ha : 0 < a) (hG : 0 < G) (hc : 0 < c)
    (hODE : a ^ 2 * acc = -(4 * Real.pi * G / c ^ 2) * E) :
    (acc = 0 ↔ E = 0) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hcoeff : 0 < 4 * Real.pi * G / c ^ 2 := by positivity
  constructor
  · intro hacc
    rw [hacc, mul_zero] at hODE
    have hz : (4 * Real.pi * G / c ^ 2) * E = 0 := by nlinarith [hODE]
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hcoeff)
  · intro hE
    rw [hE, mul_zero] at hODE
    exact (mul_eq_zero.mp hODE).resolve_left (ne_of_gt ha2)

end JanusAudit
````
