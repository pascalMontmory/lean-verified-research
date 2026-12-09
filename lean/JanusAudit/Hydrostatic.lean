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
