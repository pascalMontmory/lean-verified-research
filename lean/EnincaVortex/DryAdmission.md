# EnincaVortex/DryAdmission — source et preuves en Markdown

[Source Lean](DryAdmission.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `5221f684c079f3cbc68ba15434911b29bf6da45735168dcb5fe8451b6f9b16c9`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaVortex.DryAdmission.transverse_acceleration`
- `EnincaVortex.DryAdmission.stationary_swirl_obstruction`
- `EnincaVortex.DryAdmission.no_slip_obstruction`
- `EnincaVortex.DryAdmission.exact_rotating_failure`
- `EnincaVortex.DryAdmission.zero_swirl_transverse_witness`

## Portée enregistrée

Exact y component of convective acceleration of the Cartesian affine field; all real parameters; affine derivatives proved, no differential equation assumed.

Conditional algebraic obstruction b=0 under rho\>0,a\>0,r\>0 and the stated scalar momentum cancellation; the latter is not derived from the full PDE.

Pointwise affine no-slip trace obstruction: r\>0 and the two zero tangential traces imply a=b=0. Positivity of a is not a theorem premise.

Exact nonzero transverse acceleration -2 for the fixed affine test; with rho=1 it violates the proposed zero transverse balance.

Zero-swirl witness of the scalar transverse cancellation only; no positivity assumptions, no full pressure or boundary certificate.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! EV-DRY001/DRY-1, internal source ev-source-dry1-affine-v1 S2-S4.
Only the necessary transverse momentum equation and wall trace are certified.
Full boundary-value existence, pressure symmetry and the Laplacian bridge remain
analytic obligations. Cartesian polynomial family, no division by the radius. -/
namespace EnincaVortex.DryAdmission
noncomputable section

def ux (a b x y : ℝ) : ℝ := -a*x-b*y
def uy (a b x y : ℝ) : ℝ := b*x-a*y
def uz (a z : ℝ) : ℝ := 2*a*z

def transverseAcceleration (a b x y z : ℝ) : ℝ :=
  ux a b x y * deriv (fun s => uy a b s y) x +
  uy a b x y * deriv (fun s => uy a b x s) y +
  uz a z * deriv (fun _ : ℝ => uy a b x y) z

theorem transverse_acceleration (a b x y z : ℝ) :
    transverseAcceleration a b x y z = (a^2-b^2)*y-2*a*b*x := by
  have hx : HasDerivAt (fun s => uy a b s y) b x := by
    simpa [uy] using ((hasDerivAt_id x).const_mul b).sub_const (a*y)
  have hy : HasDerivAt (fun s => uy a b x s) (-a) y := by
    simpa [uy] using (((hasDerivAt_id y).const_mul a).const_sub (b*x))
  rw [transverseAcceleration, hx.deriv, hy.deriv]
  simp only [deriv_const, mul_zero, add_zero, ux, uy]
  ring

theorem stationary_swirl_obstruction (rho a b r z : ℝ)
    (hrho : 0 < rho) (ha : 0 < a) (hr : 0 < r)
    (momentum : rho * transverseAcceleration a b r 0 z = 0) : b = 0 := by
  rw [transverse_acceleration] at momentum
  have h : rho * a * r * b = 0 := by nlinarith [momentum]
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (mul_pos (mul_pos hrho ha) hr))

theorem no_slip_obstruction (a b r : ℝ) (hr : 0 < r)
    (wallx : ux a b r 0 = 0) (wally : uy a b r 0 = 0) : a = 0 ∧ b = 0 := by
  simp only [ux, uy, mul_zero, sub_zero] at wallx wally
  constructor
  · have h : a*r = 0 := by nlinarith [wallx]
    exact (mul_eq_zero.mp h).resolve_right (ne_of_gt hr)
  · exact (mul_eq_zero.mp wally).resolve_right (ne_of_gt hr)

theorem exact_rotating_failure : transverseAcceleration 1 1 1 0 1 = -2 := by
  rw [transverse_acceleration]
  norm_num

theorem zero_swirl_transverse_witness (rho a r z : ℝ) :
    rho * transverseAcceleration a 0 r 0 z = 0 := by
  rw [transverse_acceleration]
  ring

end
end EnincaVortex.DryAdmission
````
