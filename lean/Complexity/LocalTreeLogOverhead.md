# Complexity/LocalTreeLogOverhead — source et preuves en Markdown

[Source Lean](LocalTreeLogOverhead.lean) · [Formules et portée](../../docs/complexity.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `fcc47a5512e4fefedc7a0852bc8a8a0327a03cda3bc708c15e24f88005db2612`.
- Déclarations de ce fichier dans le catalogue : **2**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `LocalTreeLogOverhead.log_div_rpow_tendsto_zero`
- `LocalTreeLogOverhead.rpow_tendsto_atTop`

## Portée enregistrée

Exact finite algebraic identities and obstructions to restricted polynomial identity testing schemes. No proof of P≠NP, VP≠VNP or general circuit lower bounds.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Asymptotic estimates used in auditing a parameter extension of the
sumset-extractor lower bound for non-oblivious local decision trees.

This file formalizes only the analytic limits. The separator and
sumset-extractor argument remain the cited paper's proof, not a Lean theorem
in this project.
-/

open Filter
open scoped Topology

namespace LocalTreeLogOverhead

theorem log_div_rpow_tendsto_zero {c : ℝ} (hc : c < 1) :
    Tendsto (fun r : ℝ => Real.log r / r ^ (1 - c)) atTop (nhds 0) := by
  have hpow : 0 < 1 - c := by linarith
  exact (isLittleO_log_rpow_atTop hpow).tendsto_div_nhds_zero

theorem rpow_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => r ^ c) atTop atTop :=
  tendsto_rpow_atTop hc

#print axioms log_div_rpow_tendsto_zero
#print axioms rpow_tendsto_atTop

end LocalTreeLogOverhead
````
