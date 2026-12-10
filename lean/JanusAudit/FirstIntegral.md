# JanusAudit/FirstIntegral — source et preuves en Markdown

[Source Lean](FirstIntegral.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `bcbe30ba91886ff1de3db474fa3ec7f9e08b0cabdb1096f87e5b01564d4248e7`.
- Déclarations de ce fichier dans le catalogue : **7**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `JanusAudit.dust_energy_hasDerivAt`
- `JanusAudit.dust_energy_constant`
- `JanusAudit.dust_first_integral_on_Ioo`
- `JanusAudit.dust_first_integral_product`
- `JanusAudit.dust_first_integral_converse_at`
- `JanusAudit.dust_first_integral_converse_on_Ioo`
- `JanusAudit.dust_first_integral_constant_counterexample`

## Portée enregistrée

Derived obligation from EPJC 84:1226 (2024), p.16 (94),(96a). Pointwise consequence of a(x)^2\*acc=K: HasDerivAt a v(x) and HasDerivAt v acc, a(x) nonzero imply derivative zero of v^2+2K/a. K is a constant real parameter; v may vanish. Derivatives in x^0. Conditional scalar analysis only; SI consistency, full cosmology, proper time, redshift and H(z) not established. Historical comparison only: ASS 363:139 (2018), Appendix A pp.5-6 (9)-(22); conventions not identified.

Derived obligation from EPJC 84:1226 (2024), p.16 (94),(96a). On any convex real set s, HasDerivAt a v and HasDerivAt v acc at each point, a nonzero and a^2\*acc=K imply equality of v^2+2K/a at any two points of s. No division by v; no existence of ODE solutions. Derivatives in x^0. Conditional scalar analysis only; SI consistency, full cosmology, proper time, redshift and H(z) not established. Historical comparison only: ASS 363:139 (2018), Appendix A pp.5-6 (9)-(22); conventions not identified.

Derived obligation from EPJC 84:1226 (2024), p.16 (94),(96a). On a nonempty open interval (l,r), a\>0, a and deriv a differentiable at every point, and a^2\*deriv(deriv a)=K imply existence of C=(deriv a(x0))^2+2K/a(x0) with (deriv a)^2=C-2K/a everywhere. Includes turning points; no converse. Derivatives in x^0. Conditional scalar analysis only; SI consistency, full cosmology, proper time, redshift and H(z) not established. Historical comparison only: ASS 363:139 (2018), Appendix A pp.5-6 (9)-(22); conventions not identified.

Derived converse audit of EPJC 84:1226 (2024), PDF p.16 (94),(96a), not a printed converse. Real coordinate x^0; K,C arbitrary constant reals. a is represented by an ambient real function with hypotheses only on the open interval I=(l,r); no endpoint or exterior condition. No ODE premise. Given a\>0, differentiability of a and deriv a, and (deriv a)^2=C-2K/a throughout I, proves deriv a(x)\*(a(x)^2\*deriv(deriv a)(x)-K)=0 at each x in I. Such x implies l\<r. Stationary points are retained; continuity of a second derivative and density are not needed. Conditional scalar mathematics only; no physical parameter identification, SI consistency, change of time, cosmological branch, redshift, H(z) or empirical validation.

Derived converse audit of EPJC 84:1226 (2024), PDF p.16 (94),(96a), not a printed converse. Real coordinate x^0; K,C arbitrary constant reals. a is represented by an ambient real function with hypotheses only on the open interval I=(l,r); no endpoint or exterior condition. No ODE premise. Under the same positivity, twice differentiability and first-integral premises on I, and deriv a(x)!=0 at x in I, proves a(x)^2\*deriv(deriv a)(x)=K. The cancellation is confined to a nonstationary point. Conditional scalar mathematics only; no physical parameter identification, SI consistency, change of time, cosmological branch, redshift, H(z) or empirical validation.

Derived converse audit of EPJC 84:1226 (2024), PDF p.16 (94),(96a), not a printed converse. Real coordinate x^0; K,C arbitrary constant reals. a is represented by an ambient real function with hypotheses only on the open interval I=(l,r); no endpoint or exterior condition. No ODE premise. For l\<r, a\>0 and a,deriv a differentiable on I, assumes the first integral, ContinuousOn (deriv (deriv a)) I and I subset closure \{x in I | deriv a(x)!=0\}. Proves a^2\*deriv(deriv a)=K at every point of I, including stationary points, by continuity. The density is relative to I, not all real numbers. Conditional scalar mathematics only; no physical parameter identification, SI consistency, change of time, cosmological branch, redshift, H(z) or empirical validation.

Derived converse audit of EPJC 84:1226 (2024), PDF p.16 (94),(96a), not a printed converse. Real coordinate x^0; K,C arbitrary constant reals. a is represented by an ambient real function with hypotheses only on the open interval I=(l,r); no endpoint or exterior condition. No ODE premise. For any l\<r, the explicit a(x)=1, K=1, C=2 has positivity, twice differentiability, continuous second derivative and the first integral on I. The ODE fails at every point, and its universal assertion on I is false. The nonempty interval is used to refute that universal assertion. This counterexample fails the density hypothesis. Conditional scalar mathematics only; no physical parameter identification, SI consistency, change of time, cosmological branch, redshift, H(z) or empirical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Conditional consequence of Petit et al., EPJC 84:1226 (2024), PDF p.16,
(94), (96a): a^2 a'' = K, with constant K = -(4*pi*G/c^2)*E.
Derivatives below use the real coordinate x^0, not automatically proper time.
The first integral is derived here; it is not quoted as a printed equation.
Historical comparison: D'Agostini/Petit, ASS 363:139 (2018), Appendix A,
PDF pp.5-6, (9)-(22). Its time and E conventions are not identified with 2024.
See docs/JANUS-2024-FIRST-INTEGRAL.md for source checks and dimensional limits.
The forward implication never divides by velocity. The conditional converse
below derives a product identity from the first integral, then cancels velocity
only where nonzero. Its extension assumes continuity of a'' and relative
density of the nonstationary points. No redshift or field-equation derivation.
-/

namespace JanusAudit

/-- The derivative of v^2 + 2K/a vanishes, including at v=0. -/
theorem dust_energy_hasDerivAt (a v : ℝ → ℝ) (K x acc : ℝ)
    (ha : a x ≠ 0) (hda : HasDerivAt a (v x) x)
    (hdv : HasDerivAt v acc x) (hODE : a x ^ 2 * acc = K) :
    HasDerivAt (fun y => v y ^ 2 + 2 * K / a y) 0 x := by
  have h := (hdv.pow 2).add ((hda.inv ha).const_mul (2 * K))
  have hz : 2 * v x ^ (2 - 1) * acc + 2 * K * (-(v x) / a x ^ 2) = 0 := by
    rw [← hODE]
    field_simp
    ring
  convert h using 1
  simpa only [div_eq_mul_inv] using hz.symm

/-- Constancy on a convex real domain from derivative data and the ODE.
No positivity or nonvanishing of v is assumed. -/
theorem dust_energy_constant (a v acc : ℝ → ℝ) (K : ℝ) (s : Set ℝ)
    (hs : Convex ℝ s) (ha : ∀ x ∈ s, a x ≠ 0)
    (hda : ∀ x ∈ s, HasDerivAt a (v x) x)
    (hdv : ∀ x ∈ s, HasDerivAt v (acc x) x)
    (hODE : ∀ x ∈ s, a x ^ 2 * acc x = K)
    (x₀ x : ℝ) (hx₀ : x₀ ∈ s) (hx : x ∈ s) :
    v x ^ 2 + 2 * K / a x = v x₀ ^ 2 + 2 * K / a x₀ := by
  have hd : ∀ y ∈ s, HasDerivAt (fun t => v t ^ 2 + 2 * K / a t) 0 y :=
    fun y hy => dust_energy_hasDerivAt a v K y (acc y)
      (ha y hy) (hda y hy) (hdv y hy) (hODE y hy)
  have hb := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hd y hy).hasDerivWithinAt)
    (fun _ _ => (show ‖(0 : ℝ)‖ ≤ (0 : ℝ) by simp)) hx₀ hx
  have hz : ‖(v x ^ 2 + 2 * K / a x) - (v x₀ ^ 2 + 2 * K / a x₀)‖ = 0 :=
    le_antisymm (by simpa using hb) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- On a nonempty open interval, twice differentiability and the ODE imply
the first integral. The integration constant is fixed by any anchor x₀.
No continuity of the second derivative is needed as a separate hypothesis. -/
theorem dust_first_integral_on_Ioo (a : ℝ → ℝ) (K l r x₀ : ℝ)
    (hx₀ : x₀ ∈ Set.Ioo l r)
    (ha : ∀ x ∈ Set.Ioo l r, 0 < a x)
    (hd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ a x)
    (hdd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ (deriv a) x)
    (hODE : ∀ x ∈ Set.Ioo l r, a x ^ 2 * deriv (deriv a) x = K) :
    ∃ C : ℝ, C = deriv a x₀ ^ 2 + 2 * K / a x₀ ∧
      ∀ x ∈ Set.Ioo l r, deriv a x ^ 2 = C - 2 * K / a x := by
  refine ⟨deriv a x₀ ^ 2 + 2 * K / a x₀, rfl, ?_⟩
  intro x hx
  have he := dust_energy_constant a (deriv a) (deriv (deriv a)) K (Set.Ioo l r)
    (convex_Ioo l r) (fun y hy => ne_of_gt (ha y hy))
    (fun y hy => (hd y hy).hasDerivAt) (fun y hy => (hdd y hy).hasDerivAt)
    hODE x₀ x hx₀ hx
  linarith

/-- Differentiating the first integral on an open interval gives only a
product identity. No ODE is assumed, and stationary points are included.
The point x in Ioo l r already implies l < r. -/
theorem dust_first_integral_product (a : ℝ → ℝ) (K C l r : ℝ)
    (ha : ∀ x ∈ Set.Ioo l r, 0 < a x)
    (hd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ a x)
    (hdd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ (deriv a) x)
    (hfirst : ∀ x ∈ Set.Ioo l r, deriv a x ^ 2 = C - 2 * K / a x)
    (x : ℝ) (hx : x ∈ Set.Ioo l r) :
    deriv a x * (a x ^ 2 * deriv (deriv a) x - K) = 0 := by
  have ha0 : a x ≠ 0 := ne_of_gt (ha x hx)
  have hF := ((hdd x hx).hasDerivAt.pow 2).add
    (((hd x hx).hasDerivAt.inv ha0).const_mul (2 * K))
  have heq : (fun _ : ℝ => C) =ᶠ[nhds x]
      (fun y => deriv a y ^ 2 + 2 * K * (a y)⁻¹) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hyfirst := hfirst y hy
    simp only [div_eq_mul_inv] at hyfirst
    linarith
  have hz := (hF.congr_of_eventuallyEq heq).unique (hasDerivAt_const x C)
  simp only [Nat.reduceSub, pow_one] at hz
  field_simp [ha0] at hz
  nlinarith

/-- The first integral implies the acceleration equation at every
nonstationary point. No acceleration equation is a premise. -/
theorem dust_first_integral_converse_at (a : ℝ → ℝ) (K C l r : ℝ)
    (ha : ∀ x ∈ Set.Ioo l r, 0 < a x)
    (hd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ a x)
    (hdd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ (deriv a) x)
    (hfirst : ∀ x ∈ Set.Ioo l r, deriv a x ^ 2 = C - 2 * K / a x)
    (x : ℝ) (hx : x ∈ Set.Ioo l r) (hv : deriv a x ≠ 0) :
    a x ^ 2 * deriv (deriv a) x = K := by
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (dust_first_integral_product a K C l r ha hd hdd hfirst x hx)).resolve_left hv)

/-- Relative density is expressed by I being contained in the ambient
closure of {x in I | a'(x) != 0}; it does not require density in all of R.
Continuity of a'' is explicitly added. No ODE is assumed. -/
theorem dust_first_integral_converse_on_Ioo (a : ℝ → ℝ) (K C l r : ℝ)
    (_hlr : l < r)
    (ha : ∀ x ∈ Set.Ioo l r, 0 < a x)
    (hd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ a x)
    (hdd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ (deriv a) x)
    (hfirst : ∀ x ∈ Set.Ioo l r, deriv a x ^ 2 = C - 2 * K / a x)
    (hcont : ContinuousOn (deriv (deriv a)) (Set.Ioo l r))
    (hdense : Set.Ioo l r ⊆ closure {x | x ∈ Set.Ioo l r ∧ deriv a x ≠ 0}) :
    ∀ x ∈ Set.Ioo l r, a x ^ 2 * deriv (deriv a) x = K := by
  have hc : ContinuousOn a (Set.Ioo l r) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have heq : Set.EqOn (fun x => a x ^ 2 * deriv (deriv a) x) (fun _ => K)
      {x | x ∈ Set.Ioo l r ∧ deriv a x ≠ 0} := by
    intro x hx
    exact dust_first_integral_converse_at a K C l r ha hd hdd hfirst x hx.1 hx.2
  exact heq.of_subset_closure ((hc.pow 2).mul hcont) continuousOn_const
    (fun _ hx => hx.1) hdense

/-- Exact counterexample to the unrestricted converse on every nonempty
open interval: a=1, K=1, C=2. All regularity premises, including continuity
of a'', hold, but the ODE fails everywhere. -/
theorem dust_first_integral_constant_counterexample (l r : ℝ) (hlr : l < r) :
    let a : ℝ → ℝ := fun _ => 1
    (∀ x ∈ Set.Ioo l r, 0 < a x) ∧
    (∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ a x) ∧
    (∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ (deriv a) x) ∧
    ContinuousOn (deriv (deriv a)) (Set.Ioo l r) ∧
    (∀ x ∈ Set.Ioo l r, deriv a x ^ 2 = (2 : ℝ) - 2 * 1 / a x) ∧
    (∀ x ∈ Set.Ioo l r, a x ^ 2 * deriv (deriv a) x ≠ (1 : ℝ)) ∧
    ¬ (∀ x ∈ Set.Ioo l r, a x ^ 2 * deriv (deriv a) x = (1 : ℝ)) := by
  dsimp
  have hz : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by
    funext x
    exact deriv_const x 1
  have hzz : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
    funext x
    exact deriv_const x 0
  rw [hz, hzz]
  simp only [deriv_const, zero_pow (by decide : 2 ≠ 0), mul_zero]
  refine ⟨?_, ?_, ?_, continuousOn_const, ?_, ?_, ?_⟩
  · intro _ _
    norm_num
  · intro _ _
    exact differentiableAt_const 1
  · intro _ _
    exact differentiableAt_const 0
  · intro _ _
    norm_num
  · intro _ _
    norm_num
  · intro h
    obtain ⟨x, hx⟩ := Set.nonempty_Ioo.mpr hlr
    exact zero_ne_one (h x hx)

end JanusAudit
````
