# JanusAudit/FLRWNegativeVolume — source et preuves en Markdown

[Source Lean](FLRWNegativeVolume.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `3070ded56e457731d2587c9fe0294673052d96ae7ada415311e3622237c285e4`.
- Déclarations de ce fichier dans le catalogue : **1**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `JanusAudit.flrw_field_negative_volume_factor`

## Portée enregistrée

Direct specialization of existing M2 contracts A/B/C with old a=b and old b=a. qMinus is defined as sqrt(abs(det M\_a)/abs(det M\_b)), the scalar factor only of (91), EPJC 84:1226 (2024), publisher PDF p.16, DOI 10.1140/epjc/s10052-024-13569-w, matrices (92a-b), common curvature as in (95). Given real a,b,u,k,s with b,u,s,D=1-k\*u^2 nonzero: qMinus=abs(a/b)^3; if also a!=0 then qMinus\>0; if a,b\>0 then qMinus=(a/b)^3. a is unbarred, b barred, s=sin(theta); common coordinate basis and unit time-time entries. a=0 retained only algebraically, not as a nondegenerate metric. D\>0 additionally required for +---. No conclusion for distinct curvatures or variable lapse. Printed discrepancy (93) preserved and not used. No full field equation, tensor identification, coupling or kappa sign, conservation (94), material closure, clock calibration or empirical validation. One bundled adapter, not a new generalization. Candidate pending independent applicability reviews and coordinator admission.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.FLRWVolume

/-!
Source: Petit, Margnat, Zejli, EPJC 84:1226 (2024), publisher PDF p.16,
DOI 10.1140/epjc/s10052-024-13569-w, equations (91), (92a-b), (95).
PDF SHA256: 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.

Here a is the unbarred scale, b the barred scale, s = sin(theta).
This is only the scalar factor sqrt(abs(g)/abs(gbar)) in (91).
The matrices use common coordinates and common curvature k, a restriction
of (92a-b) satisfied by (95). Their time-time entries are both one.
The printed determinant (93) is not a premise and its discrepancy is retained.

Contract A allows a = 0 as algebra only. Two nondegenerate metrics require
also a != 0; signature +--- requires additionally 1-k*u^2 > 0.
Removing the absolute value uses positive scales, not just nonzero scales.
No tensor identity, kappa or coupling sign, material closure, conservation
(94), clock calibration, variable lapse or observational claim is established.
This declaration bundles three existing M2 applications; it is not a new
generalization. Applicability reviews and coordinator admission remain pending.
-/

namespace JanusAudit

/-- Negative-sector orientation of M2, with separate algebraic/positive domains. -/
theorem flrw_field_negative_volume_factor (a b u k s : ℝ)
    (hb : b ≠ 0) (hu : u ≠ 0) (hs : s ≠ 0) (hchart : 1 - k * u ^ 2 ≠ 0) :
    let qMinus := Real.sqrt (|(flrwMetric a u k s).det| / |(flrwMetric b u k s).det|)
    qMinus = |a / b| ^ 3 ∧
      (a ≠ 0 → 0 < qMinus) ∧
      (0 < a → 0 < b → qMinus = (a / b) ^ 3) := by
  change flrwVolumeFactor b a u k s = |a / b| ^ 3 ∧
    (a ≠ 0 → 0 < flrwVolumeFactor b a u k s) ∧
    (0 < a → 0 < b → flrwVolumeFactor b a u k s = (a / b) ^ 3)
  exact ⟨flrw_volume_factor_eq_abs_cube b a u k s hb hu hs hchart,
    (fun ha => flrw_volume_factor_pos b a u k s hb ha hu hs hchart),
    (fun ha hbpos => flrw_volume_factor_eq_cube b a u k s hbpos ha hu hs hchart)⟩

end JanusAudit
````
