# EnincaMath/SuperthresholdBound — source et preuves en Markdown

[Source Lean](SuperthresholdBound.lean) · [Formules et portée](../../docs/enincamath.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `575bc712fe39a1c3cae492734d1f4b1665c97741d6314195d349f54db04c3502`.
- Déclarations de ce fichier dans le catalogue : **1**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `EnincaMath.superthreshold_energy_bound`

## Portée enregistrée

For every real k and every SuperthresholdAdmissible pair a,E, under M,epsilon\>=0, eta,h\>0, delta\>eta\*h and lambda nonzero: abs(E(h)-E(0)) \<= ((3\*M\*epsilon+eta)\*h)/abs(lambda). Includes M=0, epsilon=0 and lambda\<0. No attainment premise or IsGreatest theorem. The unchanged class retains global amplitude; that clause and the strict delta condition are not needed by this upper-bound proof. No physical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaMath.SuperthresholdAttainment

/-!
EM-003, S1a only: the universal upper bound for the unchanged admissible class.
Source: em-supra-attainment-v1, version 1, S1a, lines 39-68 of
docs/programs/enincamath/EM-003-superthreshold-attainment-v1.md.
Read at base 8985310d2b5596b4bbb75bd52aaeca7c6e130085.
The derivative identity for F is reused, not assumed. No attainment premise,
restriction on k, maximum theorem or physical interpretation is introduced.
-/

namespace EnincaMath

/-- S1a for every real k and every member of the full seven-clause class.
The global amplitude and superthreshold conditions are retained in the contract;
the upper-bound argument itself needs only the anchored local derivative bounds. -/
theorem superthreshold_energy_bound
    (a E : ℝ → ℝ) (M ε η h δ k lam : ℝ)
    (hM : 0 ≤ M) (_hε : 0 ≤ ε) (_hη : 0 < η) (hh : 0 < h)
    (_hδ : η * h < δ) (hlam : lam ≠ 0)
    (hadm : SuperthresholdAdmissible M ε η h δ k lam a E) :
    |E h - E 0| ≤ ((3 * M * ε + η) * h) / |lam| := by
  let D : ℝ → ℝ := fun t => attainmentF a k t - lam * E t
  have hFd := attainmentF_hasDerivAt a k hadm.amplitude_regular
  have hDd : Differentiable ℝ D := fun t =>
    ((hFd t).sub ((hadm.energy_regular t).hasDerivAt.const_mul lam)).differentiableAt
  have hzero : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh.le⟩
  have hterminal : h ∈ Set.Icc 0 h := ⟨hh.le, le_rfl⟩
  have hDB : |D h| ≤ η * h := by
    have hb : ∀ t ∈ Set.Icc 0 h, ‖deriv D t‖ ≤ η := by
      intro t ht
      simpa only [Real.norm_eq_abs] using hadm.defect_derivative_bound t ht
    have hbound := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hDd t) hb hzero hterminal
    have hDzero : D 0 = 0 := hadm.anchored
    simpa only [Real.norm_eq_abs, hDzero, sub_zero, abs_of_pos hh] using hbound
  have hFbound : ∀ t ∈ Set.Icc 0 h,
      ‖3 * deriv a t * attainmentR a k t‖ ≤ 3 * M * ε := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hb := mul_le_mul (hadm.velocity_bound t ht) (hadm.residual_bound t ht)
      (abs_nonneg _) hM
    nlinarith
  have hFB : |attainmentF a k h - attainmentF a k 0| ≤ 3 * M * ε * h := by
    have hb := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hFd t).hasDerivWithinAt) hFbound hzero hterminal
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hh] using hb
  have hidentity : lam * (E h - E 0) =
      (attainmentF a k h - attainmentF a k 0) - D h := by
    dsimp [D]
    linarith [hadm.anchored]
  have htriangle : |lam| * |E h - E 0| ≤
      |attainmentF a k h - attainmentF a k 0| + |D h| := by
    rw [← abs_mul, hidentity]
    exact abs_sub _ _
  apply (le_div_iff (abs_pos.mpr hlam)).mpr
  nlinarith

end EnincaMath
````
