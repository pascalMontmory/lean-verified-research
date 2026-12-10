# EnincaMath/GlobalC1Profile — source et preuves en Markdown

[Source Lean](GlobalC1Profile.lean) · [Formules et portée](../../docs/enincamath.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `570ae7e018cf33192a0d8b7b7092047e73ff41cb92bef22073dacdf9cf7c2b1e`.
- Déclarations de ce fichier dans le catalogue : **7**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `EnincaMath.g5_glue_hasDerivAt`
- `EnincaMath.g5_profile_hasDerivAt`
- `EnincaMath.g5_slope_continuous`
- `EnincaMath.g5_profile_deriv`
- `EnincaMath.g5_profile_contDiff`
- `EnincaMath.g5_profile_junctions`
- `EnincaMath.g5_profile_junction_hasDerivAt`

## Portée enregistrée

Generic real gluing helper: two globally effective derivative families with equal values and derivatives at c give the actual derivative of if t\<=c then f t else g t, including the bilateral derivative at c. No physical assumption.

G5-R1: for real eta,h,r with 0\<r\<h, the exact five-piece profile from source lines 145-149 has HasDerivAt at EVERY real t, with the five-piece slope from lines 162-163. All four joins included. Positivity of eta is not needed for this regularity result; h\>0 follows. No amplitude, monotonicity, energy or supremum result.

G5-R1: for real eta and 0\<r\<h the explicit five-piece slope is continuous on all reals, including -r,0,h-r,h. No energy/admissibility/supremum claim.

G5-R1: the Mathlib actual derivative of the source five-piece profile equals the explicit source slope as functions on all reals, for real eta and 0\<r\<h.

G5-R1 only: ContDiff real 1 of the exact source profile on all reals, for real eta and 0\<r\<h. This covers eta,h\>0 and 0\<r\<h as requested, without needing positivity of eta for regularity. No C2, amplitude, monotonicity, energy admissibility or supremum claim.

G5-R1 junction table: profile values and explicit slopes at -r,0,h-r,h equal (-eta\*r/2,0), (0,eta), (eta\*(h-r),eta), (eta\*h-eta\*r/2,0), respectively, for real eta and 0\<r\<h.

G5-R1 effective bilateral HasDerivAt statements at all four joins -r,0,h-r,h, with respective derivatives 0,eta,eta,0, for real eta and 0\<r\<h.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
EM-003/G5-R1: global C1 regularity only. Internal source v1,
docs/programs/enincamath/EM-003-global-amplitude-threshold-v1.md:142-165,
base c0f0c7dc86d2d07b36620ba0d1bc0e28eb835f6d.
No energy admissibility, amplitude bound or supremum assertion.
-/
open Set Filter
open scoped Topology
namespace EnincaMath

noncomputable def g5Profile (η h r t : ℝ) : ℝ :=
  if t ≤ -r then -η * r / 2 else
  if t ≤ 0 then η * (t + t ^ 2 / (2 * r)) else
  if t ≤ h - r then η * t else
  if t ≤ h then η * t - η * (t - h + r) ^ 2 / (2 * r) else
  η * h - η * r / 2

noncomputable def g5Slope (η h r t : ℝ) : ℝ :=
  if t ≤ -r then 0 else
  if t ≤ 0 then η * (1 + t / r) else
  if t ≤ h - r then η else
  if t ≤ h then η * (h - t) / r else 0

/-- Gluing effective bilateral derivatives, including the joining point. -/
theorem g5_glue_hasDerivAt (c : ℝ) (f g f' g' : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hv : f c = g c) (hd : f' c = g' c) (t : ℝ) :
    HasDerivAt (fun x => if x ≤ c then f x else g x)
      (if t ≤ c then f' t else g' t) t := by
  rcases lt_trichotomy t c with ht | heq | ht
  · rw [if_pos ht.le]
    apply (hf t).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact if_pos (le_of_lt (show x < c from hx))
  · subst t
    rw [if_pos le_rfl]
    have hl : HasDerivWithinAt (fun x => if x ≤ c then f x else g x)
        (f' c) (Iic c) c :=
      (hf c).hasDerivWithinAt.congr (fun x hx => if_pos hx) (if_pos le_rfl)
    have hr : HasDerivWithinAt (fun x => if x ≤ c then f x else g x)
        (f' c) (Ioi c) c := by
      rw [hd]
      exact (hg c).hasDerivWithinAt.congr
        (fun x hx => if_neg (not_le_of_gt (show c < x from hx))) (by simpa using hv)
    have hh := hl.union hr
    simpa only [Iic_union_Ioi, hasDerivWithinAt_univ] using hh
  · rw [if_neg (not_le_of_gt ht)]
    apply (hg t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact if_neg (not_le_of_gt (show c < x from hx))

/-- The five source formulas have the stated actual derivative at every real point. -/
theorem g5_profile_hasDerivAt (η h r : ℝ) (hr : 0 < r) (hrh : r < h) (t : ℝ) :
    HasDerivAt (g5Profile η h r) (g5Slope η h r t) t := by
  have rn : r ≠ 0 := ne_of_gt hr
  have hn : 0 < h - r := sub_pos.mpr hrh
  have H1 : ∀ x : ℝ, HasDerivAt (fun x => η * (x + x ^ 2 / (2 * r)))
      (η * (1 + x / r)) x := by
    intro x
    convert ((hasDerivAt_id x).add (((hasDerivAt_id x).pow 2).div_const (2*r))).const_mul η using 1
    dsimp
    field_simp
    ring
  have H2 : ∀ x : ℝ, HasDerivAt (fun x => η * x) η x := by
    intro x
    simpa using (hasDerivAt_id x).const_mul η
  have H3 : ∀ x : ℝ, HasDerivAt (fun x => η*x - η*(x-h+r)^2/(2*r))
      (η*(h-x)/r) x := by
    intro x
    convert (H2 x).sub (((((hasDerivAt_id x).sub_const h).add_const r).pow 2).const_mul η |>.div_const (2*r)) using 1
    dsimp
    field_simp
    ring
  unfold g5Profile g5Slope
  apply g5_glue_hasDerivAt
  · intro x; exact hasDerivAt_const x _
  · apply g5_glue_hasDerivAt
    · exact H1
    · apply g5_glue_hasDerivAt
      · exact H2
      · apply g5_glue_hasDerivAt
        · exact H3
        · intro x; exact hasDerivAt_const x _
        · field_simp [rn]
          ring
        · simp
      · simp only [if_pos (show h-r ≤ h by linarith)]
        ring
      · simp only [if_pos (show h-r ≤ h by linarith)]
        field_simp [rn]
    · simp [hn.le]
    · simp [hn.le]
  · simp only [if_pos (show -r ≤ (0:ℝ) by linarith)]
    field_simp [rn]
    ring
  · simp only [if_pos (show -r ≤ (0:ℝ) by linarith)]
    field_simp [rn]

/-- Continuity of the explicit derivative, with all four matching values proved. -/
theorem g5_slope_continuous (η h r : ℝ) (hr : 0 < r) (hrh : r < h) :
    Continuous (g5Slope η h r) := by
  have rn : r ≠ 0 := ne_of_gt hr
  have hn : 0 ≤ h - r := (sub_pos.mpr hrh).le
  have join : ∀ (c : ℝ) (f g : ℝ → ℝ), Continuous f → Continuous g →
      f c = g c → Continuous (fun x => if x ≤ c then f x else g x) := by
    intro c f g hf hg hv
    exact hf.if_le hg continuous_id continuous_const (fun x hx => by simpa [hx] using hv)
  unfold g5Slope
  apply join
  · exact continuous_const
  · apply join
    · exact continuous_const.mul (continuous_const.add (continuous_id.div_const r))
    · apply join
      · exact continuous_const
      · apply join
        · exact (continuous_const.mul (continuous_const.sub continuous_id)).div_const r
        · exact continuous_const
        · simp
      · simp only [if_pos (show h-r ≤ h by linarith)]
        field_simp [rn]
    · simp [hn]
  · simp only [if_pos (show -r ≤ (0:ℝ) by linarith)]
    field_simp [rn]

/-- The library derivative is exactly the displayed five-piece slope. -/
theorem g5_profile_deriv (η h r : ℝ) (hr : 0 < r) (hrh : r < h) :
    deriv (g5Profile η h r) = g5Slope η h r := by
  funext t
  exact (g5_profile_hasDerivAt η h r hr hrh t).deriv

/-- G5-R1: C1 on the whole real line; no positivity of η is needed for regularity. -/
theorem g5_profile_contDiff (η h r : ℝ) (hr : 0 < r) (hrh : r < h) :
    ContDiff ℝ 1 (g5Profile η h r) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (g5_profile_hasDerivAt η h r hr hrh t).differentiableAt, ?_⟩
  rw [g5_profile_deriv η h r hr hrh]
  exact g5_slope_continuous η h r hr hrh

/-- The value and slope table at -r, 0, h-r, h (source lines 155-160). -/
theorem g5_profile_junctions (η h r : ℝ) (hr : 0 < r) (hrh : r < h) :
    (g5Profile η h r (-r) = -η*r/2 ∧ g5Slope η h r (-r) = 0) ∧
    (g5Profile η h r 0 = 0 ∧ g5Slope η h r 0 = η) ∧
    (g5Profile η h r (h-r) = η*(h-r) ∧ g5Slope η h r (h-r) = η) ∧
    (g5Profile η h r h = η*h-η*r/2 ∧ g5Slope η h r h = 0) := by
  have rn : r ≠ 0 := ne_of_gt hr
  have hh : 0 < h := lt_trans hr hrh
  have hn : 0 < h-r := sub_pos.mpr hrh
  simp only [g5Profile, g5Slope]
  simp only [if_pos le_rfl, if_neg (show ¬ (0:ℝ) ≤ -r by linarith),
    if_neg (show ¬ h-r ≤ -r by linarith), if_neg (not_le_of_gt hn),
    if_neg (show ¬ h ≤ -r by linarith), if_neg (not_le_of_gt hh),
    if_neg (show ¬ h ≤ h-r by linarith)]
  simp
  field_simp [rn]
  ring

/-- Explicit effective bilateral derivatives at every join, not one-sided surrogates. -/
theorem g5_profile_junction_hasDerivAt (η h r : ℝ) (hr : 0 < r) (hrh : r < h) :
    HasDerivAt (g5Profile η h r) 0 (-r) ∧
    HasDerivAt (g5Profile η h r) η 0 ∧
    HasDerivAt (g5Profile η h r) η (h-r) ∧
    HasDerivAt (g5Profile η h r) 0 h := by
  obtain ⟨h1, h2, h3, h4⟩ := g5_profile_junctions η h r hr hrh
  exact ⟨(g5_profile_hasDerivAt η h r hr hrh (-r)).congr_deriv h1.2,
    (g5_profile_hasDerivAt η h r hr hrh 0).congr_deriv h2.2,
    (g5_profile_hasDerivAt η h r hr hrh (h-r)).congr_deriv h3.2,
    (g5_profile_hasDerivAt η h r hr hrh h).congr_deriv h4.2⟩

end EnincaMath
````
