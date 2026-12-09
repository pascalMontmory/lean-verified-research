# JanusAudit/Hydrostatic — source et preuves en Markdown

[Source Lean](Hydrostatic.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `4d9defe8469dd1f8a89a68f80949867d036e529d7f723d903ac85b7cfff152a6`.
- Déclarations de ce fichier dans le catalogue : **6**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.hydrostatic_mass_substitution`
- `JanusAudit.hydrostatic_gradient_eq`
- `JanusAudit.newtonianPressure_hasDerivAt`
- `JanusAudit.newtonianPressure_surface`
- `JanusAudit.hydrostatic_gradient_integral`
- `JanusAudit.pressure_eq_of_hydrostatic`

## Portée enregistrée

EPJC 84:1226 (2024), publisher PDF p.20, (117),(119). rho is constant. Physical domain R\>0, 0\<=r\<=R, G\>0,rho\>=0,c\>0; theorems use weaker explicit conditions. p(R)=0 is an added boundary hypothesis, not quoted from this page. Conditional calculation only: no derivation from field equations, control of the Newtonian limit, proper volume, metric identification, unit formalization or empirical validation. For real G,rho,c,r with c!=0 and r!=0, replaces the integral-defined geometricMass using the proved (117) and establishes equality of the two printed right-hand sides of (119).

EPJC 84:1226 (2024), publisher PDF p.20, (117),(119). rho is constant. Physical domain R\>0, 0\<=r\<=R, G\>0,rho\>=0,c\>0; theorems use weaker explicit conditions. p(R)=0 is an added boundary hypothesis, not quoted from this page. Conditional calculation only: no derivation from field equations, control of the Newtonian limit, proper volume, metric identification, unit formalization or empirical validation. For real G,rho,c,r with c!=0 and r!=0, simplifies the mass-based right-hand side of (119) to -(4\*pi\*G\*rho^2/3)\*r.

EPJC 84:1226 (2024), publisher PDF p.20, (117),(119). rho is constant. Physical domain R\>0, 0\<=r\<=R, G\>0,rho\>=0,c\>0; theorems use weaker explicit conditions. p(R)=0 is an added boundary hypothesis, not quoted from this page. Conditional calculation only: no derivation from field equations, control of the Newtonian limit, proper volume, metric identification, unit formalization or empirical validation. For all real G,rho,R,r, differentiates the derived polynomial newtonianPressure=(2\*pi\*G\*rho^2/3)\*(R^2-r^2) and obtains -(4\*pi\*G\*rho^2/3)\*r. This polynomial is a derived result, not a quotation of (119).

EPJC 84:1226 (2024), publisher PDF p.20, (117),(119). rho is constant. Physical domain R\>0, 0\<=r\<=R, G\>0,rho\>=0,c\>0; theorems use weaker explicit conditions. p(R)=0 is an added boundary hypothesis, not quoted from this page. Conditional calculation only: no derivation from field equations, control of the Newtonian limit, proper volume, metric identification, unit formalization or empirical validation. For all real G,rho,R, checks the added boundary condition newtonianPressure(G,rho,R,R)=0.

EPJC 84:1226 (2024), publisher PDF p.20, (117),(119). rho is constant. Physical domain R\>0, 0\<=r\<=R, G\>0,rho\>=0,c\>0; theorems use weaker explicit conditions. p(R)=0 is an added boundary hypothesis, not quoted from this page. Conditional calculation only: no derivation from field equations, control of the Newtonian limit, proper volume, metric identification, unit formalization or empirical validation. For all real G,rho,r,R, computes the oriented integral from r to R of -(4\*pi\*G\*rho^2/3)\*s as -newtonianPressure(G,rho,R,r).

EPJC 84:1226 (2024), publisher PDF p.20, (117),(119). rho is constant. Physical domain R\>0, 0\<=r\<=R, G\>0,rho\>=0,c\>0; theorems use weaker explicit conditions. p(R)=0 is an added boundary hypothesis, not quoted from this page. Conditional calculation only: no derivation from field equations, control of the Newtonian limit, proper volume, metric identification, unit formalization or empirical validation. Assumes c!=0, p continuous on \[0,R\], the first equality of (119) as HasDerivAt on (0,R) with integral-defined geometricMass, p(R)=0, and r in \[0,R\]. Proves p(r)=(2\*pi\*G\*rho^2/3)\*(R^2-r^2) by the fundamental theorem of calculus. No derivative or singular quotient assumed at the center; continuity fixes p(0). Existence of admissible r implies R\>=0; R=0 is trivial. Does not assume the integrated formula.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.GeometricMass

/-!
Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), publisher PDF,
page 20, (117) and (119); src-2024-epjc, eq-2024-hydrostatic-limit.
DOI 10.1140/epjc/s10052-024-13569-w.
PDF SHA-256: 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
Text and image checked on 2026-11-25 by the producing AI agent.

Printed (119): dp/dr = -rho*m*c^2/r^2 = -(G*rho/r^2)*(4*pi*r^3*rho/3).
geometricMass is the integral in (117), already evaluated in GeometricMass.
rho is spatially constant. The rational substitution requires c != 0, r != 0.
The polynomial pressure below is a DERIVED result with an ADDED boundary
condition p(R)=0, not a formula or boundary condition quoted from page 20.

The last theorem assumes the first equality of (119) as an ODE and integrates
it; it does not derive that ODE from a field equation or a relativistic limit.
Continuity on [0,R] fixes the center without evaluating the singular printed
quotient at zero; the ODE is only assumed on (0,R). The candidate pressure is
also checked by differentiation and at the surface independently of uniqueness.
Physical interpretation: R>0, 0<=r<=R, G>0, rho>=0, c>0; algebraic theorems
state only the weaker hypotheses they need. [m]=length, [p]=mass/(length*time^2).
No units, proper volume, metric identification, controlled Newtonian limit,
field-equation derivation or empirical validation is formalized here.
-/

open MeasureTheory Set

namespace JanusAudit

theorem hydrostatic_mass_substitution (G rho c r : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    -rho * geometricMass G rho c r * c ^ 2 / r ^ 2 =
      -(G * rho / r ^ 2) * (4 * Real.pi * r ^ 3 * rho / 3) := by
  rw [geometricMass_eq G rho c r hc]
  field_simp [hc, hr]
  ring

theorem hydrostatic_gradient_eq (G rho c r : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    -rho * geometricMass G rho c r * c ^ 2 / r ^ 2 =
      -(4 * Real.pi * G * rho ^ 2 / 3) * r := by
  rw [hydrostatic_mass_substitution G rho c r hc hr]
  field_simp [hr]
  ring

noncomputable def newtonianPressure (G rho R r : ℝ) : ℝ :=
  (2 * Real.pi * G * rho ^ 2 / 3) * (R ^ 2 - r ^ 2)

theorem newtonianPressure_hasDerivAt (G rho R r : ℝ) :
    HasDerivAt (newtonianPressure G rho R)
      (-(4 * Real.pi * G * rho ^ 2 / 3) * r) r := by
  unfold newtonianPressure
  convert (((hasDerivAt_const r (R ^ 2)).sub ((hasDerivAt_id r).pow 2)).const_mul
    (2 * Real.pi * G * rho ^ 2 / 3)) using 1
  simp only [id_eq]
  ring

theorem newtonianPressure_surface (G rho R : ℝ) :
    newtonianPressure G rho R R = 0 := by
  simp [newtonianPressure]

theorem hydrostatic_gradient_integral (G rho r R : ℝ) :
    (∫ s in r..R, -(4 * Real.pi * G * rho ^ 2 / 3) * s) =
      -newtonianPressure G rho R r := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  unfold newtonianPressure
  ring

theorem pressure_eq_of_hydrostatic (G rho c R : ℝ) (hc : c ≠ 0)
    (p : ℝ → ℝ) (hp : ContinuousOn p (Icc 0 R))
    (hode : ∀ s ∈ Ioo 0 R,
      HasDerivAt p (-rho * geometricMass G rho c s * c ^ 2 / s ^ 2) s)
    (hboundary : p R = 0) (r : ℝ) (hr : r ∈ Icc 0 R) :
    p r = newtonianPressure G rho R r := by
  have hderiv : ∀ s ∈ Ioo r R,
      HasDerivAt p (-(4 * Real.pi * G * rho ^ 2 / 3) * s) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_le_of_lt hr.1 hs.1
    have h := hode s ⟨hs0, hs.2⟩
    rwa [hydrostatic_gradient_eq G rho c s hc (ne_of_gt hs0)] at h
  have hint : IntervalIntegrable
      (fun s : ℝ => -(4 * Real.pi * G * rho ^ 2 / 3) * s) volume r R :=
    (continuous_const.mul continuous_id).intervalIntegrable r R
  have hcont : ContinuousOn p (Icc r R) :=
    hp.mono (fun _ hs => ⟨le_trans hr.1 hs.1, hs.2⟩)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2 hcont hderiv hint
  rw [hydrostatic_gradient_integral, hboundary, zero_sub] at h
  exact neg_injective h.symm

end JanusAudit
````
