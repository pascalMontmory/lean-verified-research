# EnincaMath/GlobalProfileBounds — source et preuves en Markdown

[Source Lean](GlobalProfileBounds.lean) · [Formules et portée](../../docs/enincamath.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `1fee4e874b84b09156aadd90bbb5f956612d90cbfbcc936c2230f230ce5532f7`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `EnincaMath.g5_profile_deriv_bounds`
- `EnincaMath.g5_profile_bounds`
- `EnincaMath.g5_profile_abs_le`

## Portée enregistrée

Bp only: eta,h,r real, eta\>0 and 0\<r\<h. For every real t, 0\<=deriv(g5Profile eta h r)(t)\<=eta, including all four junctions. Reuses g5\_profile\_deriv; slope bounds are derived branch by branch, not assumed.

Ba only: eta,h,r real, eta\>0 and 0\<r\<h. For every real t, -eta\*r/2\<=g5Profile eta h r t\<=eta\*h-eta\*r/2. Monotonicity follows from the proved nonnegative derivative and existing global differentiability; existing junction values and constant tails give the bounds.

Ba consequence only: eta,h,r real, eta\>0 and 0\<r\<h imply abs(g5Profile eta h r t)\<=eta\*h for every real t. Derived from the two-sided range bound and parameter inequalities. No effective energy defect, energy admissibility, G5a or supremum assertion.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaMath.GlobalC1Profile
import Mathlib.Analysis.Calculus.MeanValue

/-!
EM-003/G5-R2, Bp/Ba only. Internal source v1:
docs/programs/enincamath/EM-003-global-amplitude-threshold-v1.md:162-165.
Initiative base 95cbadd30fa377444cfad203aacc2d9a5498dcd6; identical source
and G5-R1 definitions at cb1f9adadd34e3c016d6b9c59dc12913ca158f18.
No energy admissibility, G5a, supremum or physical assertion.
-/

namespace EnincaMath

/-- Bp: bounds for the actual derivative, including all four junctions. -/
theorem g5_profile_deriv_bounds (η h r : ℝ) (hη : 0 < η)
    (hr : 0 < r) (hrh : r < h) (t : ℝ) :
    0 ≤ deriv (g5Profile η h r) t ∧ deriv (g5Profile η h r) t ≤ η := by
  rw [g5_profile_deriv η h r hr hrh]
  unfold g5Slope
  split_ifs with hleft hzero hmiddle hright
  · exact ⟨le_rfl, hη.le⟩
  · have hlo : -1 ≤ t / r := (le_div_iff hr).2 (by linarith)
    have hhi : t / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hzero hr.le
    constructor
    · exact mul_nonneg hη.le (by linarith)
    · nlinarith
  · exact ⟨hη.le, le_rfl⟩
  · constructor
    · exact div_nonneg (mul_nonneg hη.le (sub_nonneg.mpr hright)) hr.le
    · apply (div_le_iff hr).2
      have : h - t ≤ r := by linarith
      exact mul_le_mul_of_nonneg_left this hη.le
  · exact ⟨le_rfl, hη.le⟩

/-- Ba: the profile lies between its two constant tails on the whole real line. -/
theorem g5_profile_bounds (η h r : ℝ) (hη : 0 < η)
    (hr : 0 < r) (hrh : r < h) (t : ℝ) :
    -η * r / 2 ≤ g5Profile η h r t ∧
      g5Profile η h r t ≤ η * h - η * r / 2 := by
  have hmono : Monotone (g5Profile η h r) :=
    monotone_of_deriv_nonneg
      (fun x => (g5_profile_hasDerivAt η h r hr hrh x).differentiableAt)
      (fun x => (g5_profile_deriv_bounds η h r hη hr hrh x).1)
  obtain ⟨hleft, _, _, hright⟩ := g5_profile_junctions η h r hr hrh
  constructor
  · by_cases ht : t ≤ -r
    · simp only [g5Profile, if_pos ht, le_refl]
    · rw [← hleft.1]
      exact hmono (le_of_not_ge ht)
  · by_cases ht : t ≤ h
    · rw [← hright.1]
      exact hmono ht
    · have h1 : ¬ t ≤ -r := by linarith
      have h2 : ¬ t ≤ 0 := by linarith
      have h3 : ¬ t ≤ h - r := by linarith
      simp only [g5Profile, if_neg h1, if_neg h2, if_neg h3, if_neg ht, le_refl]

/-- Ba consequence at the source threshold delta = eta*h. -/
theorem g5_profile_abs_le (η h r : ℝ) (hη : 0 < η)
    (hr : 0 < r) (hrh : r < h) (t : ℝ) :
    |g5Profile η h r t| ≤ η * h := by
  obtain ⟨hlo, hhi⟩ := g5_profile_bounds η h r hη hr hrh t
  have hprod : η * r ≤ η * h := mul_le_mul_of_nonneg_left hrh.le hη.le
  have hpos : 0 ≤ η * r := mul_nonneg hη.le hr.le
  apply abs_le.mpr
  constructor <;> nlinarith

end EnincaMath
````
