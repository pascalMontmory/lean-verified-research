# EnincaMath/EffectiveProfile — source et preuves en Markdown

[Source Lean](EffectiveProfile.lean) · [Formules et portée](../../docs/enincamath.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `3c266aa169128a308b36e0629fa945b5bd8e229066d692290180824cef81150b`.
- Déclarations de ce fichier dans le catalogue : **11**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `EnincaMath.g5_affine_hasDerivAt`
- `EnincaMath.g5_affine_deriv`
- `EnincaMath.g5_affine_second_deriv`
- `EnincaMath.g5_affine_contDiff`
- `EnincaMath.g5_affine_FR`
- `EnincaMath.g5_effective_defect_eq`
- `EnincaMath.g5_energy_hasDerivAt`
- `EnincaMath.g5_energy_contDiff`
- `EnincaMath.g5_effective_defect_hasDerivAt`
- `EnincaMath.g5_effective_defect_bounds`
- `EnincaMath.g5_effective_strict_energy_bound`

## Portée enregistrée

A1: for all real M,t, HasDerivAt (g5Affine M) M t. Effective derivative of a(t)=1+Mt; no sign hypothesis.

A1: deriv (g5Affine M) is the constant function M for every real M.

A1: deriv (deriv (g5Affine M)) is zero for every real M.

A1: g5Affine M is ContDiff R 2 on all R, without sign conditions.

A1: for all M,epsilon,t and the encoded k=epsilon-M^2, attainmentF=3\*epsilon\*g5Affine M and attainmentR=epsilon. Derived from effective derivatives.

A2: lambda nonzero implies g5EffectiveDefect M epsilon eta h r lambda equals -g5Profile eta h r as functions on all R. No regularity or sign hypothesis needed for this identity.

A3: 0\<r\<h implies the bilateral derivative of g5Energy at every t equals (3\*epsilon\*M+g5Slope eta h r t)/lambda. No sign condition; lambda=0 allowed only by Lean total division, outside the scientific quotient contract.

A3: 0\<r\<h implies g5Energy is ContDiff R 1 globally. Lambda=0 in the signature uses total division and is excluded by the effective-defect contract.

A3: lambda nonzero and 0\<r\<h imply actual bilateral derivative of F-lambda\*E is -g5Slope at every real point, by the global identity A2.

P10-P12: lambda nonzero, eta\>0 and 0\<r\<h imply D(0)=0 and, for all real t, abs(D(t))\<=eta\*h and abs(deriv D t)\<=eta, for the actual D=F-lambda\*E. M,epsilon arbitrary; all bounds derived from existing G5 results.

G3 specialization: M,epsilon\>=0, eta\>0, 0\<r\<h and lambda nonzero imply abs(E(h)-E(0))\<(3\*M\*epsilon\*h+eta\*h)/abs(lambda), for constructed E and k=epsilon-M^2. Discharges all twelve G3 premises; no terminal equality, supremum or physical validity claim.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaMath.GlobalProfileBounds
import EnincaMath.StrictEnergyBound

/-!
EM-003: A1-A3 and transfer to the actual defect F-lambda*E.
Internal source: docs/programs/enincamath/EM-003-G5-G3-premises-v1.md,
section 2 (A1-A3), section 3 (P01-P12), base
e4966913441955c068d5be67f59eb9c50d7f0aeb.
The profile and its bounds are reused, not postulated as energy hypotheses.
No terminal equality, supremum, superthreshold specialization or physics claim.
-/

namespace EnincaMath

noncomputable def g5Affine (M t : ℝ) : ℝ := 1 + M * t

noncomputable def g5Energy (M ε η h r lam t : ℝ) : ℝ :=
  (3 * ε * g5Affine M t + g5Profile η h r t) / lam

noncomputable def g5EffectiveDefect (M ε η h r lam t : ℝ) : ℝ :=
  attainmentF (g5Affine M) (ε - M ^ 2) t - lam * g5Energy M ε η h r lam t

/-- A1: actual first derivative of the affine witness. -/
theorem g5_affine_hasDerivAt (M t : ℝ) : HasDerivAt (g5Affine M) M t := by
  simpa only [g5Affine, mul_one] using
    ((hasDerivAt_id t).const_mul M).const_add 1

theorem g5_affine_deriv (M : ℝ) : deriv (g5Affine M) = fun _ => M := by
  funext t
  exact (g5_affine_hasDerivAt M t).deriv

theorem g5_affine_second_deriv (M : ℝ) : deriv (deriv (g5Affine M)) = fun _ => 0 := by
  rw [g5_affine_deriv]
  funext t
  exact (hasDerivAt_const t M).deriv

theorem g5_affine_contDiff (M : ℝ) : ContDiff ℝ 2 (g5Affine M) := by
  exact contDiff_const.add (contDiff_const.mul contDiff_id)

/-- A1: F and R follow from their effective definitions, for k = epsilon - M^2. -/
theorem g5_affine_FR (M ε t : ℝ) :
    attainmentF (g5Affine M) (ε - M ^ 2) t = 3 * ε * g5Affine M t ∧
    attainmentR (g5Affine M) (ε - M ^ 2) t = ε := by
  simp only [attainmentF, attainmentR, g5_affine_deriv, deriv_const]
  constructor <;> ring

/-- A2: equality of functions on all of R, before taking any derivative. -/
theorem g5_effective_defect_eq (M ε η h r lam : ℝ) (hlam : lam ≠ 0) :
    g5EffectiveDefect M ε η h r lam = fun t => -g5Profile η h r t := by
  funext t
  unfold g5EffectiveDefect g5Energy
  rw [(g5_affine_FR M ε t).1]
  field_simp [hlam]

/-- A3: bilateral derivative of the constructed E, at every join as well. -/
theorem g5_energy_hasDerivAt (M ε η h r lam : ℝ)
    (hr : 0 < r) (hrh : r < h) (t : ℝ) :
    HasDerivAt (g5Energy M ε η h r lam)
      ((3 * ε * M + g5Slope η h r t) / lam) t := by
  exact (((g5_affine_hasDerivAt M t).const_mul (3 * ε)).add
    (g5_profile_hasDerivAt η h r hr hrh t)).div_const lam

theorem g5_energy_contDiff (M ε η h r lam : ℝ)
    (hr : 0 < r) (hrh : r < h) :
    ContDiff ℝ 1 (g5Energy M ε η h r lam) := by
  have ha : ContDiff ℝ 1 (g5Affine M) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  exact ((contDiff_const.mul ha).add (g5_profile_contDiff η h r hr hrh)).div_const lam

/-- A3: the derivative belongs to F-lambda*E, not to an independent variable D. -/
theorem g5_effective_defect_hasDerivAt (M ε η h r lam : ℝ)
    (hlam : lam ≠ 0) (hr : 0 < r) (hrh : r < h) (t : ℝ) :
    HasDerivAt (g5EffectiveDefect M ε η h r lam) (-g5Slope η h r t) t := by
  rw [g5_effective_defect_eq M ε η h r lam hlam]
  exact (g5_profile_hasDerivAt η h r hr hrh t).neg

/-- P10-P12: anchoring and global amplitude/actual derivative bounds are derived. -/
theorem g5_effective_defect_bounds (M ε η h r lam : ℝ)
    (hlam : lam ≠ 0) (hη : 0 < η) (hr : 0 < r) (hrh : r < h) :
    g5EffectiveDefect M ε η h r lam 0 = 0 ∧
    (∀ t : ℝ, |g5EffectiveDefect M ε η h r lam t| ≤ η * h) ∧
    (∀ t : ℝ, |deriv (g5EffectiveDefect M ε η h r lam) t| ≤ η) := by
  have heq := g5_effective_defect_eq M ε η h r lam hlam
  refine ⟨?_, ?_, ?_⟩
  · simp only [heq, (g5_profile_junctions η h r hr hrh).2.1.1, neg_zero]
  · intro t
    rw [heq, abs_neg]
    exact g5_profile_abs_le η h r hη hr hrh t
  · intro t
    rw [(g5_effective_defect_hasDerivAt M ε η h r lam hlam hr hrh t).deriv, abs_neg]
    have hb := g5_profile_deriv_bounds η h r hη hr hrh t
    rw [g5_profile_deriv η h r hr hrh] at hb
    rw [abs_of_nonneg hb.1]
    exact hb.2

/-- All twelve G3 premises are discharged for this witness; no gap is assumed. -/
theorem g5_effective_strict_energy_bound (M ε η h r lam : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η)
    (hr : 0 < r) (hrh : r < h) (hlam : lam ≠ 0) :
    |g5Energy M ε η h r lam h - g5Energy M ε η h r lam 0| <
      (3 * M * ε * h + η * h) / |lam| := by
  obtain ⟨h0, hamp, hD⟩ := g5_effective_defect_bounds M ε η h r lam hlam hη hr hrh
  apply g3_strict_energy_bound (g5Affine M) (g5Energy M ε η h r lam)
    M ε η h (ε - M ^ 2) lam (g5_affine_contDiff M)
    (fun t => (g5_energy_hasDerivAt M ε η h r lam hr hrh t).differentiableAt)
    hM hε hη (lt_trans hr hrh) hlam
  · intro t _
    rw [g5_affine_deriv, abs_of_nonneg hM]
  · intro t _
    rw [(g5_affine_FR M ε t).2, abs_of_nonneg hε]
  · exact h0
  · exact hamp
  · intro t _
    exact hD t

end EnincaMath
````
