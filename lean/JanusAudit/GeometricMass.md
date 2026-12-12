# JanusAudit/GeometricMass — source et preuves en Markdown

[Source Lean](GeometricMass.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `90a54c97d8bf7b3bc33fbeed3bb6666a5bf60a271fc6f12cfca2111c984ae667`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `JanusAudit.sphere_shell_intervalIntegrable`
- `JanusAudit.sphere_shell_integral`
- `JanusAudit.geometricMass_eq`

## Portée enregistrée

EPJC 84:1226 (2024), publisher PDF p.20, second equality of (117). Dummy integration variable renamed s; rho is constant. Oriented interval integral over real Lebesgue volume. Physical radius r\>=0; negative endpoints are mathematical only. No derivation of (116), identification with a metric-derived mass, proper-volume formula, field equations, Newtonian limit, stellar solution or empirical validation; units not formalized. All r: real. Proves integrability of s |-\> 4\*pi\*s^2 between 0 and r using continuity; no integrability premise assumed.

EPJC 84:1226 (2024), publisher PDF p.20, second equality of (117). Dummy integration variable renamed s; rho is constant. Oriented interval integral over real Lebesgue volume. Physical radius r\>=0; negative endpoints are mathematical only. No derivation of (116), identification with a metric-derived mass, proper-volume formula, field equations, Newtonian limit, stellar solution or empirical validation; units not formalized. All r: real. Computes integral from 0 to r of 4\*pi\*s^2 as 4\*pi\*r^3/3 using Mathlib integral\_pow; no premise assumes its value.

EPJC 84:1226 (2024), publisher PDF p.20, second equality of (117). Dummy integration variable renamed s; rho is constant. Oriented interval integral over real Lebesgue volume. Physical radius r\>=0; negative endpoints are mathematical only. No derivation of (116), identification with a metric-derived mass, proper-volume formula, field equations, Newtonian limit, stellar solution or empirical validation; units not formalized. G,rho,c,r: real, c!=0. geometricMass is DEFINED by (G\*rho/c^2) times the integral, not by the closed form. Proves geometricMass = 4\*pi\*G\*rho\*r^3/(3\*c^2) using the computed integral. rho constant by scalar parameter; no sign assumptions are needed for this identity.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), publisher PDF,
page 20, second equality of (117); source id: src-2024-epjc.
DOI: 10.1140/epjc/s10052-024-13569-w.
PDF SHA-256: 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
Text and image of page 20 checked on 2026-11-25 by the producing AI agent.

The printed bound variable r is renamed s. rho is one constant real number,
not a radial density function. The integral is an oriented real interval
integral with respect to Lebesgue volume; its integrability is proved.
geometricMass denotes ONLY the integral expression in (117), not a mass
derived from a metric. No assumption states the evaluated integral.
The physical domain is r >= 0 and c != 0; the integral identity itself holds
for every real endpoint r. At r = 0 both sides vanish. Negative endpoints
are a mathematical extension, not negative physical radii.

In ordinary units [rho] = mass/length^3, [G] = length^3/(mass*time^2),
[c] = length/time, so geometricMass has dimension length. Units are not
encoded in Lean. No derivation of (116), field equation, proper spatial
volume, stellar solution, Newtonian limit or empirical validation is claimed.
-/

open MeasureTheory

namespace JanusAudit

noncomputable def geometricMass (G rho c r : ℝ) : ℝ :=
  (G * rho / c ^ 2) * ∫ s in (0 : ℝ)..r, 4 * Real.pi * s ^ 2

theorem sphere_shell_intervalIntegrable (r : ℝ) :
    IntervalIntegrable (fun s : ℝ => 4 * Real.pi * s ^ 2) volume 0 r := by
  exact (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 r

theorem sphere_shell_integral (r : ℝ) :
    (∫ s in (0 : ℝ)..r, 4 * Real.pi * s ^ 2) = 4 * Real.pi * r ^ 3 / 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem geometricMass_eq (G rho c r : ℝ) (hc : c ≠ 0) :
    geometricMass G rho c r = 4 * Real.pi * G * rho * r ^ 3 / (3 * c ^ 2) := by
  unfold geometricMass
  rw [sphere_shell_integral]
  field_simp [hc]
  ring

end JanusAudit
````
