# EnincaMath/EffectiveProfileSignedBounds — source et preuves en Markdown

[Source Lean](EffectiveProfileSignedBounds.lean) · [Formules et portée](../../docs/enincamath.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `555571945a7aa3165e50367b65ea2fa809bfd751a78e9e19739124fcd2999906`.
- Déclarations de ce fichier dans le catalogue : **1**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `EnincaMath.g5_effective_defect_signed_bounds`

## Portée enregistrée

For lambda nonzero, eta\>0, 0\<r\<h, any real M,epsilon,t: -eta\*h+eta\*r/2 \<= (F-lambda\*E)(t) \<= eta\*r/2 and -eta \<= deriv(F-lambda\*E)(t) \<= 0. Actual defect of the constructed affine witness; global real domain. No terminal equality, supremum or physical assertion.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaMath.EffectiveProfile

/-!
EM-003/A1-A3 consolidation: signed bounds for the actual defect F-lambda*E.
Internal source: EM-003-global-amplitude-threshold-v1.md, G5, lines 142-167,
at base e4966913441955c068d5be67f59eb9c50d7f0aeb.
Applicability: EM-003-A1A3-support-consolidation-v1.md, S1.
No new piecewise proof, terminal equality, supremum or physical claim.
-/

namespace EnincaMath

/-- Negation transports Ba/Bp to the actual defect, on the whole real line. -/
theorem g5_effective_defect_signed_bounds (M ε η h r lam : ℝ)
    (hlam : lam ≠ 0) (hη : 0 < η) (hr : 0 < r) (hrh : r < h) (t : ℝ) :
    (-η * h + η * r / 2 ≤ g5EffectiveDefect M ε η h r lam t ∧
      g5EffectiveDefect M ε η h r lam t ≤ η * r / 2) ∧
    (-η ≤ deriv (g5EffectiveDefect M ε η h r lam) t ∧
      deriv (g5EffectiveDefect M ε η h r lam) t ≤ 0) := by
  obtain ⟨hlo, hhi⟩ := g5_profile_bounds η h r hη hr hrh t
  have hs := g5_profile_deriv_bounds η h r hη hr hrh t
  rw [g5_profile_deriv η h r hr hrh] at hs
  constructor
  · rw [g5_effective_defect_eq M ε η h r lam hlam]
    constructor <;> linarith
  · rw [(g5_effective_defect_hasDerivAt M ε η h r lam hlam hr hrh t).deriv]
    constructor <;> linarith [hs.1, hs.2]

end EnincaMath
````
