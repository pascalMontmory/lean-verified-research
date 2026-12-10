# EnincaMath/StrictEnergyBound — source et preuves en Markdown

[Source Lean](StrictEnergyBound.lean) · [Formules et portée](../../docs/enincamath.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `20f9207d034486c1a91d22fe6e7e84492af1253cc3bcd2b635a084fb48018c46`.
- Déclarations de ce fichier dans le catalogue : **1**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `EnincaMath.g3_strict_energy_bound`

## Portée enregistrée

G3 only under C\_D: real a of class C2, E differentiable on all reals, M,epsilon\>=0, eta,h\>0, fixed real k and lambda!=0; |a prime|\<=M and |R|\<=epsilon on \[0,h\], actual D=F-lambda\*E anchored at zero, |D|\<=eta\*h on all reals and |deriv D|\<=eta on \[0,h\]. Derive |E(h)-E(0)|\<(3\*M\*epsilon\*h+eta\*h)/|lambda|, reusing G2 and attainmentF\_hasDerivAt; intermediate Lipschitz and F-increment bounds are proved, not premises. M=0 and epsilon=0 allowed; both signs of lambda. No uniform gap, nonemptiness witness, G4/G5, supremum, variable parameters, almost-everywhere substitute or physical conclusion.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaMath.GlobalAmplitudeThreshold
import EnincaMath.PrescribedKAttainment

/-!
EM-003, G3 only: strict energy increment under the differentiable contract C_D.
Internal source v1: docs/programs/enincamath/EM-003-global-amplitude-threshold-v1.md,
lines 96-109; definitions and hypotheses at lines 35-49.
Source checked at 542be273f42d3d3bc1efb036c1731a6f3caa5cd3.
Here delta is substituted by eta*h; D is the actual defect F-lambda*E.
No physical interpretation, uniform gap, attainment witness or supremum claim.
-/

open Set Filter
open scoped Topology

namespace EnincaMath

/-- G3: derive both intermediate bounds from C_D, then reuse G2. -/
theorem g3_strict_energy_bound
    (a E : ℝ → ℝ) (M ε η h k lam : ℝ)
    (ha : ContDiff ℝ 2 a) (hE : Differentiable ℝ E)
    (hM : 0 ≤ M) (_hε : 0 ≤ ε) (hη : 0 < η) (hh : 0 < h)
    (hlam : lam ≠ 0)
    (hp : ∀ t ∈ Icc 0 h, |deriv a t| ≤ M)
    (hR : ∀ t ∈ Icc 0 h, |attainmentR a k t| ≤ ε)
    (h0 : attainmentF a k 0 - lam * E 0 = 0)
    (hamp : ∀ t : ℝ, |attainmentF a k t - lam * E t| ≤ η * h)
    (hD' : ∀ t ∈ Icc 0 h,
      |deriv (fun x => attainmentF a k x - lam * E x) t| ≤ η) :
    |E h - E 0| < (3 * M * ε * h + η * h) / |lam| := by
  let D : ℝ → ℝ := fun t => attainmentF a k t - lam * E t
  have hFd := attainmentF_hasDerivAt a k ha
  have hDd : Differentiable ℝ D := fun t =>
    ((hFd t).sub ((hE t).hasDerivAt.const_mul lam)).differentiableAt
  have hLip : ∀ x ∈ Icc 0 h, ∀ y ∈ Icc 0 h,
      |D x - D y| ≤ η * |x - y| := by
    intro x hx y hy
    have hb : ∀ t ∈ Icc 0 h, ‖deriv D t‖ ≤ η := by
      intro t ht
      simpa only [Real.norm_eq_abs] using hD' t ht
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => hDd t) hb hy hx
  have hstrict : |D h| < η * h :=
    g2_support_strict_terminal D h η (deriv D h) hh hη h0 hLip
      (hDd h).hasDerivAt (Filter.eventually_of_forall hamp)
  have hFbound : ∀ t ∈ Icc 0 h,
      ‖3 * deriv a t * attainmentR a k t‖ ≤ 3 * M * ε := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hb := mul_le_mul (hp t ht) (hR t ht) (abs_nonneg _) hM
    nlinarith
  have hFB : |attainmentF a k h - attainmentF a k 0| ≤ 3 * M * ε * h := by
    have hb := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hFd t).hasDerivWithinAt) hFbound
      (show (0 : ℝ) ∈ Icc 0 h from ⟨le_rfl, hh.le⟩)
      (show h ∈ Icc 0 h from ⟨hh.le, le_rfl⟩)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hh] using hb
  have hidentity : lam * (E h - E 0) =
      (attainmentF a k h - attainmentF a k 0) - D h := by
    dsimp [D]
    linarith [h0]
  have htriangle : |lam| * |E h - E 0| ≤
      |attainmentF a k h - attainmentF a k 0| + |D h| := by
    rw [← abs_mul, hidentity]
    exact abs_sub _ _
  apply (lt_div_iff (abs_pos.mpr hlam)).mpr
  nlinarith

end EnincaMath
````
