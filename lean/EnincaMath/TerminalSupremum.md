# EnincaMath/TerminalSupremum — source et preuves en Markdown

[Source Lean](TerminalSupremum.lean) · [Formules et portée](../../docs/enincamath.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `e160f2191372c65ffa9ec6ca269c0a21326524a05f13cb23dfdb90f2379a62f1`.
- Déclarations de ce fichier dans le catalogue : **8**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaMath.g5_sup_witness_admissible`
- `EnincaMath.g5_sup_witness_mem`
- `EnincaMath.g5_sup_radius_bounds`
- `EnincaMath.g5_sup_precision_certificate`
- `EnincaMath.g5_sup_set_nonempty`
- `EnincaMath.g5_sup_member_lt`
- `EnincaMath.g5_sup_isLUB`
- `EnincaMath.g5_sup_bound_not_mem`

## Portée enregistrée

For real M,epsilon\>=0, eta\>0, 0\<r\<h and lambda nonzero, g5Affine M and g5Energy M epsilon eta h r lambda satisfy all seven clauses of G5SupAdmissible. The actual defect is F-lambda\*E and its amplitude bound is global; no terminal bound is assumed.

Under M,epsilon\>=0, eta\>0, 0\<r\<h and lambda nonzero, the terminal absolute increment of the existing g5Energy witness belongs to the complete g5SupSet, not merely to an affine image defined in place of that set.

For eta,h,rho\>0 and lambda nonzero, r=min(h/2,abs(lambda)\*rho/eta) satisfies 0\<r, r\<=h/2, r\<h and r\<=abs(lambda)\*rho/eta. No conditions on M or epsilon are required.

For real M,epsilon\>=0, eta,h,rho\>0 and lambda nonzero, explicitly let r=min(h/2,abs(lambda)\*rho/eta), a=g5Affine M, E=g5Energy M epsilon eta h r lambda, s=abs(E(h)-E(0)). Proves 0\<r\<h, admissibility, s in S, U-s=eta\*r/(2\*abs(lambda)), 0\<U-s\<=rho/2\<rho. Here k=epsilon-M^2 remains fixed independently of rho.

For M,epsilon\>=0, eta,h\>0 and lambda nonzero, the complete set g5SupSet is nonempty, witnessed by the existing effective profile at r=h/2 without any supremum premise.

For M,epsilon\>=0, eta,h\>0 and lambda nonzero, every s in the complete g5SupSet satisfies s\<g5SupBound=(3\*M\*epsilon\*h+eta\*h)/abs(lambda). Applies G3 to an arbitrary admissible pair with k=epsilon-M^2; not restricted to affine witnesses.

For M,epsilon\>=0, eta,h\>0 and lambda nonzero, IsLUB (g5SupSet M epsilon eta h lambda) (g5SupBound M epsilon eta h lambda). Upper bound follows from G3 for every admissible pair; leastness follows from the explicit positive-precision certificate, not from a supremum assumption.

For M,epsilon\>=0, eta,h\>0 and lambda nonzero, g5SupBound does not belong to the complete g5SupSet. Includes M=0, epsilon=0 and negative lambda; excludes eta\<=0, h\<=0, lambda=0, arbitrary prescribed k and physical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaMath.TerminalEnergyGap

/-!
EM-003/G5-SUP-1, O1-O4. Internal mathematical source, version 1:
docs/programs/enincamath/EM-003-G5-SUP-1-reproducibility-v1.md,
sections O1-O4, at 3f80a17fd66dd4832e555445bec33a914d1d922d.
The set contains all admissible pairs, not just the constructed affine family.
The scalar hypotheses are explicit in the theorems, not conclusions in Adm.
G3, EffectiveProfile and G5a are reused without changing their proofs.
No physical interpretation, arbitrary prescribed k, or originality claim.
-/

open Set

namespace EnincaMath

/-- O1: the seven clauses of Adm, with the actual defect and fixed k*=epsilon-M^2. -/
structure G5SupAdmissible (M ε η h lam : ℝ) (a E : ℝ → ℝ) : Prop where
  amplitude_regular : ContDiff ℝ 2 a
  energy_regular : Differentiable ℝ E
  velocity_bound : ∀ t ∈ Icc 0 h, |deriv a t| ≤ M
  residual_bound : ∀ t ∈ Icc 0 h, |attainmentR a (ε - M ^ 2) t| ≤ ε
  anchored : attainmentF a (ε - M ^ 2) 0 - lam * E 0 = 0
  defect_bound : ∀ t : ℝ, |attainmentF a (ε - M ^ 2) t - lam * E t| ≤ η * h
  defect_derivative_bound : ∀ t ∈ Icc 0 h,
    |deriv (fun x => attainmentF a (ε - M ^ 2) x - lam * E x) t| ≤ η

/-- O1: the complete set of terminal absolute increments. No upper bound is assumed. -/
def g5SupSet (M ε η h lam : ℝ) : Set ℝ :=
  {s | ∃ a E : ℝ → ℝ, G5SupAdmissible M ε η h lam a E ∧ s = |E h - E 0|}

noncomputable def g5SupBound (M ε η h lam : ℝ) : ℝ :=
  (3 * M * ε * h + η * h) / |lam|

/-- SUP-b: an exact real parameter, with no numerical search. -/
noncomputable def g5SupRadius (η h lam ρ : ℝ) : ℝ := min (h / 2) (|lam| * ρ / η)

/-- O2: package the existing effective-profile proofs into all seven clauses. -/
theorem g5_sup_witness_admissible (M ε η h r lam : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η)
    (hr : 0 < r) (hrh : r < h) (hlam : lam ≠ 0) :
    G5SupAdmissible M ε η h lam (g5Affine M) (g5Energy M ε η h r lam) := by
  obtain ⟨h0, hamp, hD⟩ := g5_effective_defect_bounds M ε η h r lam hlam hη hr hrh
  refine ⟨g5_affine_contDiff M,
    fun t => (g5_energy_hasDerivAt M ε η h r lam hr hrh t).differentiableAt,
    ?_, ?_, h0, hamp, ?_⟩
  · intro t _
    rw [g5_affine_deriv, abs_of_nonneg hM]
  · intro t _
    rw [(g5_affine_FR M ε t).2, abs_of_nonneg hε]
  · intro t _
    exact hD t

/-- O2: every existing witness with 0<r<h belongs to the complete set. -/
theorem g5_sup_witness_mem (M ε η h r lam : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η)
    (hr : 0 < r) (hrh : r < h) (hlam : lam ≠ 0) :
    |g5Energy M ε η h r lam h - g5Energy M ε η h r lam 0| ∈
      g5SupSet M ε η h lam := by
  exact ⟨g5Affine M, g5Energy M ε η h r lam,
    g5_sup_witness_admissible M ε η h r lam hM hε hη hr hrh hlam, rfl⟩

/-- O3: both branches of the minimum are positive; r is strictly below h. -/
theorem g5_sup_radius_bounds (η h lam ρ : ℝ)
    (hη : 0 < η) (hh : 0 < h) (hlam : lam ≠ 0) (hρ : 0 < ρ) :
    0 < g5SupRadius η h lam ρ ∧
    g5SupRadius η h lam ρ ≤ h / 2 ∧
    g5SupRadius η h lam ρ < h ∧
    g5SupRadius η h lam ρ ≤ |lam| * ρ / η := by
  have hp : 0 < |lam| * ρ / η := div_pos (mul_pos (abs_pos.mpr hlam) hρ) hη
  have hh2 : 0 < h / 2 := half_pos hh
  have hrh : g5SupRadius η h lam ρ ≤ h / 2 := min_le_left _ _
  exact ⟨lt_min hh2 hp, hrh, lt_of_le_of_lt hrh (by linarith), min_le_right _ _⟩

/-- O3, SUP-b/SUP-c: an admissible member and its exact positive gap for every rho>0. -/
theorem g5_sup_precision_certificate (M ε η h lam ρ : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η) (hh : 0 < h)
    (hlam : lam ≠ 0) (hρ : 0 < ρ) :
    let r := g5SupRadius η h lam ρ
    let a := g5Affine M
    let E := g5Energy M ε η h r lam
    let s := |E h - E 0|
    0 < r ∧ r < h ∧ G5SupAdmissible M ε η h lam a E ∧
    s ∈ g5SupSet M ε η h lam ∧
    g5SupBound M ε η h lam - s = η * r / (2 * |lam|) ∧
    0 < g5SupBound M ε η h lam - s ∧
    g5SupBound M ε η h lam - s ≤ ρ / 2 ∧ ρ / 2 < ρ := by
  dsimp only
  obtain ⟨hr, _, hrh, hrρ⟩ := g5_sup_radius_bounds η h lam ρ hη hh hlam hρ
  have hgap : g5SupBound M ε η h lam -
      |g5Energy M ε η h (g5SupRadius η h lam ρ) lam h -
        g5Energy M ε η h (g5SupRadius η h lam ρ) lam 0| =
      η * g5SupRadius η h lam ρ / (2 * |lam|) := by
    rw [g5_energy_terminal_abs M ε η h (g5SupRadius η h lam ρ) lam
      hM hε hη hr hrh hlam]
    unfold g5SupBound
    ring
  have hden : 0 < 2 * |lam| := mul_pos (by norm_num) (abs_pos.mpr hlam)
  have hsmall : η * g5SupRadius η h lam ρ / (2 * |lam|) ≤ ρ / 2 := by
    apply (div_le_iff hden).mpr
    have hmul := (le_div_iff hη).mp hrρ
    nlinarith
  refine ⟨hr, hrh,
    g5_sup_witness_admissible M ε η h _ lam hM hε hη hr hrh hlam,
    g5_sup_witness_mem M ε η h _ lam hM hε hη hr hrh hlam, hgap, ?_, ?_, ?_⟩
  · rw [hgap]
    exact div_pos (mul_pos hη hr) hden
  · rw [hgap]
    exact hsmall
  · linarith

/-- O4: nonemptiness is witnessed at r=h/2 independently of any supremum claim. -/
theorem g5_sup_set_nonempty (M ε η h lam : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η) (hh : 0 < h) (hlam : lam ≠ 0) :
    (g5SupSet M ε η h lam).Nonempty := by
  exact ⟨_, g5_sup_witness_mem M ε η h (h / 2) lam
    hM hε hη (half_pos hh) (by linarith) hlam⟩

/-- O4: G3 controls every admissible pair, including those outside the affine family. -/
theorem g5_sup_member_lt (M ε η h lam s : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η) (hh : 0 < h) (hlam : lam ≠ 0)
    (hs : s ∈ g5SupSet M ε η h lam) : s < g5SupBound M ε η h lam := by
  obtain ⟨a, E, hadm, rfl⟩ := hs
  exact g3_strict_energy_bound a E M ε η h (ε - M ^ 2) lam
    hadm.amplitude_regular hadm.energy_regular hM hε hη hh hlam
    hadm.velocity_bound hadm.residual_bound hadm.anchored
    hadm.defect_bound hadm.defect_derivative_bound

/-- O4: upper bound from G3, leastness from the explicit precision certificate. -/
theorem g5_sup_isLUB (M ε η h lam : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η) (hh : 0 < h) (hlam : lam ≠ 0) :
    IsLUB (g5SupSet M ε η h lam) (g5SupBound M ε η h lam) := by
  constructor
  · intro s hs
    exact (g5_sup_member_lt M ε η h lam s hM hε hη hh hlam hs).le
  · intro b hb
    by_contra hnot
    have hρ : 0 < g5SupBound M ε η h lam - b := sub_pos.mpr (lt_of_not_ge hnot)
    obtain ⟨_, _, _, hmem, _, _, hsmall, _⟩ :=
      g5_sup_precision_certificate M ε η h lam (g5SupBound M ε η h lam - b)
        hM hε hη hh hlam hρ
    have hbnd := hb hmem
    linarith

/-- O4: the least upper bound is not attained anywhere in the complete set. -/
theorem g5_sup_bound_not_mem (M ε η h lam : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η) (hh : 0 < h) (hlam : lam ≠ 0) :
    g5SupBound M ε η h lam ∉ g5SupSet M ε η h lam := by
  intro hs
  exact (lt_irrefl _) (g5_sup_member_lt M ε η h lam _ hM hε hη hh hlam hs)

end EnincaMath
````
