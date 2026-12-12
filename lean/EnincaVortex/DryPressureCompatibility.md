# EnincaVortex/DryPressureCompatibility — source et preuves en Markdown

[Source Lean](DryPressureCompatibility.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `150307db2f7f7f5f594af815ee2c9f1d0d87b65c41620b69c5aa3affa8c08892`.
- Déclarations de ce fichier dans le catalogue : **10**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaVortex.DryPressureCompatibility.ground_noSlip`
- `EnincaVortex.DryPressureCompatibility.velocity_derivatives`
- `EnincaVortex.DryPressureCompatibility.mechanical_terms`
- `EnincaVortex.DryPressureCompatibility.affine_derivative_increment`
- `EnincaVortex.DryPressureCompatibility.rectangle_pressure_compatibility`
- `EnincaVortex.DryPressureCompatibility.admission_pressure_obstruction`
- `EnincaVortex.DryPressureCompatibility.kinematic_witness`
- `EnincaVortex.DryPressureCompatibility.boundary_flux_density`
- `EnincaVortex.DryPressureCompatibility.vertical_terms`
- `EnincaVortex.DryPressureCompatibility.noSwirl_pressure_solution`

## Portée enregistrée

Ground trace only; no mass or momentum balance.

Seven actual coordinate derivative identities; not full Navier-Stokes.

Divergence zero, two advective components, two Laplacians and axial vorticity only; no general density continuity, full momentum balance or integrated flux theorem.

Mean-value argument on \[0,1\]; no fluid hypothesis or integral assumed.

Necessary compatibility from four edge increments; no C2 or equality of mixed partials assumed; no sufficiency claim.

Restricted polynomial family only; stationary constant-density constant-viscosity force-free horizontal mechanical specialization. No general EV-E001/002 certification or nonexistence of dry vortices.

Pointwise trace, axial velocity and axial vorticity only; incompatible with force-free stationary pressure when rho != 0, not a solution.

Radial numerator and top axial velocity only. On r=2 the first quantity is twice the outward normal velocity; no surface integral or total flux balance proved.

Actual vertical advection and Laplacian; not a pressure equation by themselves.

Three stationary mechanical component identities. Does not itself prove continuity, fluxes, boundaries, constitutive stress divergence, global regularity, energy closure or dry swirling existence; b=0 changes the swirl boundary data.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
EV-Q004 / DRY-1-P: necessary pressure compatibility for one no-slip dry
admission ansatz. Source: ev-source-dry001-pressure-v1, S1-S5, P1-P5.
This rules out a restricted velocity family, not dry ingestion vortices.
-/
namespace EnincaVortex.DryPressureCompatibility
noncomputable section

def vx (a b x y z : ℝ) : ℝ := -a * z * x - b * z * y
def vy (a b x y z : ℝ) : ℝ := -a * z * y + b * z * x
def vz (a z : ℝ) : ℝ := a * z ^ 2

def dx (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := deriv (fun s => f s y z) x
def dy (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := deriv (fun s => f x s z) y
def dz (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := deriv (fun s => f x y s) z

def adv (a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  vx a b x y z * dx f x y z + vy a b x y z * dy f x y z + vz a z * dz f x y z

def lap (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  dx (dx f) x y z + dy (dy f) x y z + dz (dz f) x y z

theorem ground_noSlip (a b x y : ℝ) :
    vx a b x y 0 = 0 ∧ vy a b x y 0 = 0 ∧ vz a 0 = 0 := by
  simp [vx, vy, vz]

theorem velocity_derivatives (a b x y z : ℝ) :
    dx (vx a b) x y z = -a * z ∧ dy (vx a b) x y z = -b * z ∧
    dz (vx a b) x y z = -a * x - b * y ∧
    dx (vy a b) x y z = b * z ∧ dy (vy a b) x y z = -a * z ∧
    dz (vy a b) x y z = -a * y + b * x ∧
    deriv (vz a) z = 2 * a * z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [dx, vx] using ((hasDerivAt_id x).const_mul (-a * z) |>.sub_const (b * z * y)).deriv
  · simpa [dx, dy, vx] using ((hasDerivAt_id y).const_mul (b * z) |>.const_sub (-a * z * x)).deriv
  · convert (((hasDerivAt_id z).const_mul (-a)).mul_const x |>.sub
      (((hasDerivAt_id z).const_mul b).mul_const y)).deriv using 1
    simp [dz, vx]
  · simpa [dx, vy] using ((hasDerivAt_id x).const_mul (b * z) |>.const_add (-a * z * y)).deriv
  · simpa [dy, vy] using ((hasDerivAt_id y).const_mul (-a * z) |>.add_const (b * z * x)).deriv
  · convert (((hasDerivAt_id z).const_mul (-a)).mul_const y |>.add
      (((hasDerivAt_id z).const_mul b).mul_const x)).deriv using 1
    simp [dz, vy]
  · convert (((hasDerivAt_id z).pow 2).const_mul a).deriv using 1
    simp [vz]
    ring

theorem mechanical_terms (a b x y z : ℝ) :
    dx (vx a b) x y z + dy (vy a b) x y z + deriv (vz a) z = 0 ∧
    adv a b (vx a b) x y z = z^2 * (-b^2*x + a*b*y) ∧
    adv a b (vy a b) x y z = z^2 * (-a*b*x - b^2*y) ∧
    lap (vx a b) x y z = 0 ∧ lap (vy a b) x y z = 0 ∧
    dx (vy a b) x y z - dy (vx a b) x y z = 2*b*z := by
  have hd := velocity_derivatives a b x y z
  have hx : dx (vx a b) = fun _ _ z => -a*z := by funext x y z; exact (velocity_derivatives a b x y z).1
  have hy : dy (vx a b) = fun _ _ z => -b*z := by funext x y z; exact (velocity_derivatives a b x y z).2.1
  have hz : dz (vx a b) = fun x y _ => -a*x-b*y := by funext x y z; exact (velocity_derivatives a b x y z).2.2.1
  have kx : dx (vy a b) = fun _ _ z => b*z := by funext x y z; exact (velocity_derivatives a b x y z).2.2.2.1
  have ky : dy (vy a b) = fun _ _ z => -a*z := by funext x y z; exact (velocity_derivatives a b x y z).2.2.2.2.1
  have kz : dz (vy a b) = fun x y _ => -a*y+b*x := by funext x y z; exact (velocity_derivatives a b x y z).2.2.2.2.2.1
  rcases hd with ⟨h1,h2,h3,h4,h5,h6,h7⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1,h5,h7]; ring
  · simp only [adv, h1,h2,h3,vx,vy,vz]; ring
  · simp only [adv, h4,h5,h6,vx,vy,vz]; ring
  · unfold lap
    rw [hx, hy, hz]
    simp [dx, dy, dz]
  · unfold lap
    rw [kx, ky, kz]
    simp [dx, dy, dz]
  · rw [h4,h2]; ring

-- The endpoint identity follows from derivatives, not from an assumed integral.
theorem affine_derivative_increment (f : ℝ → ℝ) (A B : ℝ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (A*t+B) t) :
    f 1 - f 0 = A/2 + B := by
  let g : ℝ → ℝ := fun t => f t - (A/2*t^2+B*t)
  have hg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt g 0 (Set.Icc (0 : ℝ) 1) t := by
    have hp := (((hasDerivAt_id t).pow 2).const_mul (A/2)).add ((hasDerivAt_id t).const_mul B)
    have h := (hf t ht).sub hp
    convert h.hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1) using 1
    dsimp [g]
    ring
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(0 : ℝ)‖ ≤ (0 : ℝ) := by intros; simp
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
  have hz : g 1 - g 0 = 0 := norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _))
  dsimp [g] at hz
  norm_num at hz
  linarith

theorem rectangle_pressure_compatibility (p : ℝ → ℝ → ℝ) (A B C D : ℝ)
    (hx : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => p s y) (A*x+B*y) x)
    (hy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => p x s) (C*x+D*y) y) : B = C := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have x0 := affine_derivative_increment (fun s => p s 0) A (B*0) (fun x hx' => hx x hx' 0 h0)
  have x1 := affine_derivative_increment (fun s => p s 1) A (B*1) (fun x hx' => hx x hx' 1 h1)
  have y0 := affine_derivative_increment (fun s => p 0 s) D (C*0)
    (fun y hy' => by simpa [add_comm] using hy 0 h0 y hy')
  have y1 := affine_derivative_increment (fun s => p 1 s) D (C*1)
    (fun y hy' => by simpa [add_comm] using hy 1 h1 y hy')
  nlinarith only [x0,x1,y0,y1]

-- Only the horizontal momentum equations on the interior plane z=1 are needed.
theorem admission_pressure_obstruction (a b rho mu : ℝ) (p : ℝ → ℝ → ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hrho : rho ≠ 0)
    (hx : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => p s y)
        (mu * lap (vx a b) x y 1 - rho * adv a b (vx a b) x y 1) x)
    (hy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => p x s)
        (mu * lap (vy a b) x y 1 - rho * adv a b (vy a b) x y 1) y) : False := by
  have px : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => p s y) ((rho*b^2)*x+(-rho*a*b)*y) x := by
    intro x hxx y hyy
    convert hx x hxx y hyy using 1
    rw [(mechanical_terms a b x y 1).2.2.2.1, (mechanical_terms a b x y 1).2.1]
    ring
  have py : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => p x s) ((rho*a*b)*x+(rho*b^2)*y) y := by
    intro x hxx y hyy
    convert hy x hxx y hyy using 1
    rw [(mechanical_terms a b x y 1).2.2.2.2.1, (mechanical_terms a b x y 1).2.2.1]
    ring
  have hc := rectangle_pressure_compatibility p _ _ _ _ px py
  have hn : rho*a*b ≠ 0 := mul_ne_zero (mul_ne_zero hrho ha) hb
  apply hn
  linarith only [hc]

theorem kinematic_witness :
    vx 1 1 0 0 0 = 0 ∧ vy 1 1 0 0 0 = 0 ∧ vz 1 2 = 4 ∧
    dx (vy 1 1) 0 0 1 - dy (vx 1 1) 0 0 1 = 2 := by
  refine ⟨by norm_num [vx], by norm_num [vy], by norm_num [vz], ?_⟩
  simpa using (mechanical_terms 1 1 0 0 1).2.2.2.2.2


theorem boundary_flux_density (a b x y z : ℝ) :
    x * vx a b x y z + y * vy a b x y z = -a*z*(x^2+y^2) ∧
    vz a 2 = 4*a := by
  constructor <;> dsimp [vx, vy, vz] <;> ring

def pressure0 (rho mu a z : ℝ) : ℝ := 2*mu*a*z-rho*a^2*z^4/2

theorem vertical_terms (a b x y z : ℝ) :
    adv a b (fun _ _ s => vz a s) x y z = 2*a^2*z^3 ∧
    lap (fun _ _ s => vz a s) x y z = 2*a := by
  have hx : dx (fun _ _ s => vz a s) = fun _ _ _ => 0 := by
    funext x y z; simp [dx]
  have hy : dy (fun _ _ s => vz a s) = fun _ _ _ => 0 := by
    funext x y z; simp [dy]
  have hz : dz (fun _ _ s => vz a s) = fun _ _ z => 2*a*z := by
    funext x y z; exact (velocity_derivatives a b x y z).2.2.2.2.2.2
  constructor
  · unfold adv
    rw [hx, hy, hz]
    dsimp [vz]
    ring
  · unfold lap
    rw [hx, hy, hz]
    simp only [dx, dy, dz, deriv_const, zero_add]
    simpa using ((hasDerivAt_id z).const_mul (2*a)).deriv

theorem noSwirl_pressure_solution (a rho mu x y z : ℝ) :
    rho * adv a 0 (vx a 0) x y z =
      -dx (fun _ _ s => pressure0 rho mu a s) x y z + mu * lap (vx a 0) x y z ∧
    rho * adv a 0 (vy a 0) x y z =
      -dy (fun _ _ s => pressure0 rho mu a s) x y z + mu * lap (vy a 0) x y z ∧
    rho * adv a 0 (fun _ _ s => vz a s) x y z =
      -dz (fun _ _ s => pressure0 rho mu a s) x y z +
        mu * lap (fun _ _ s => vz a s) x y z := by
  have hp : deriv (pressure0 rho mu a) z = 2*mu*a-2*rho*a^2*z^3 := by
    convert (((hasDerivAt_id z).const_mul (2*mu*a)).sub
      ((((hasDerivAt_id z).pow 4).const_mul (rho*a^2)).div_const 2)).deriv using 1
    simp [pressure0]
    ring
  have hm := mechanical_terms a 0 x y z
  have hv := vertical_terms a 0 x y z
  refine ⟨?_, ?_, ?_⟩
  · rw [hm.2.1, hm.2.2.2.1]
    simp [dx]
  · rw [hm.2.2.1, hm.2.2.2.2.1]
    simp [dy]
  · rw [hv.1, hv.2]
    change rho * (2*a^2*z^3) = -deriv (pressure0 rho mu a) z + mu*(2*a)
    rw [hp]
    ring

end
end EnincaVortex.DryPressureCompatibility

#print axioms EnincaVortex.DryPressureCompatibility.ground_noSlip
#print axioms EnincaVortex.DryPressureCompatibility.velocity_derivatives
#print axioms EnincaVortex.DryPressureCompatibility.mechanical_terms
#print axioms EnincaVortex.DryPressureCompatibility.affine_derivative_increment
#print axioms EnincaVortex.DryPressureCompatibility.rectangle_pressure_compatibility
#print axioms EnincaVortex.DryPressureCompatibility.admission_pressure_obstruction
#print axioms EnincaVortex.DryPressureCompatibility.kinematic_witness
#print axioms EnincaVortex.DryPressureCompatibility.boundary_flux_density
#print axioms EnincaVortex.DryPressureCompatibility.vertical_terms
#print axioms EnincaVortex.DryPressureCompatibility.noSwirl_pressure_solution
````
