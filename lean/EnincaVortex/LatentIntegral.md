# EnincaVortex/LatentIntegral — source et preuves en Markdown

[Source Lean](LatentIntegral.lean) · [Formules et portée](../../docs/enincavortex.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `df04ee2f9a8d46aa1ab4a26a9a418ec9b089faa105aee25a1e5e8825e81bf892`.
- Déclarations de ce fichier dans le catalogue : **7**.
- Recompilation et audit du projet terminés : `2026-12-17T23:57:18.664786+00:00`.

## Énoncés indexés

- `EnincaVortex.LatentRotating.annular_transport`
- `EnincaVortex.LatentRotating.weighted_continuity`
- `EnincaVortex.LatentRotating.weighted_local`
- `EnincaVortex.LatentRotating.integrated_rates`
- `EnincaVortex.LatentRotating.annular_measure`
- `EnincaVortex.LatentRotating.initial_integral`
- `EnincaVortex.LatentRotating.annular_balance`

## Portée enregistrée

Transport sur \[0,1/32\] × \[1,2\] par Fubini et calcul intégral pour une densité continue en étiquette, de dérivée temporelle conjointement continue. Variation, dérivée relative et intégrabilité du taux intégré.

Continuité conjointe des deux taux pondérés et continuité en étiquette des deux densités énergétiques sur le rectangle de P2.

Dérivées temporelles de a E\_D et a E\_C et dérivée en étiquette de −F\_D sur le rectangle de P2.

Intégrales des taux pondérés en étiquette, orientation des flux de D et retrait de C. Intégrabilité des énergies et du retrait pondérés.

Jacobien radial des deux expériences, flux de pression nul de C et bornes thermodynamiques de P2 sur le rectangle.

Égalité des énergies intégrées et puissance nette de pression nulle pour D à t = 0.

Bilans pondérés de C et D par unité d’angle et de hauteur, dérivées relatives, intégrabilité temporelle et écart exact depuis l’état initial commun sur \[0,1/32\].

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import EnincaVortex.LatentRotating
import Mathlib.MeasureTheory.Constructions.Prod.Integral
import Mathlib.MeasureTheory.Integral.FundThmCalculus

/-! EV-LAT001-P3, EV-E083. Derived from ev-source-lat001-rotating-v1 S1-S5.
Energy per unit height and angle. Label measure r dr = a da, density one.
The two moving material boundaries need not have matching pressure work. -/
namespace EnincaVortex.LatentRotating
noncomputable section
open MeasureTheory Set

def totalD (t : ℝ) : ℝ := ∫ a in (1 : ℝ)..2, a * energyD t a
def totalC (t : ℝ) : ℝ := ∫ a in (1 : ℝ)..2, a * energyC t a
def sink (t : ℝ) : ℝ := ∫ a in (1 : ℝ)..2, a * rate t a
def powerD (t : ℝ) : ℝ := fluxD t 1 - fluxD t 2

local notation "J" => Icc (0 : ℝ) (1/32)
local notation "A" => Icc (1 : ℝ) 2

theorem annular_transport (f g : ℝ → ℝ → ℝ)
    (hf : ∀ t ∈ J, ContinuousOn (f t) A)
    (hg : ContinuousOn (Function.uncurry g) (J ×ˢ A))
    (hd : ∀ t ∈ J, ∀ a ∈ A, HasDerivAt (fun s => f s a) (g t a) t)
    (t : ℝ) (ht : t ∈ J) :
    (∫ a in (1 : ℝ)..2, f t a) - (∫ a in (1 : ℝ)..2, f 0 a) =
      (∫ s in (0 : ℝ)..t, ∫ a in (1 : ℝ)..2, g s a) ∧
    HasDerivWithinAt (fun s => ∫ a in (1 : ℝ)..2, f s a)
      (∫ a in (1 : ℝ)..2, g t a) J t ∧
    IntervalIntegrable (fun s => ∫ a in (1 : ℝ)..2, g s a) volume 0 t := by
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have h0 : (0 : ℝ) ∈ J := by constructor <;> norm_num
  have row (s : ℝ) (hs : s ∈ J) : ContinuousOn (g s) A :=
    hg.comp (continuous_const.prod_mk continuous_id).continuousOn
      (fun _ ha => ⟨hs, ha⟩)
  have col (a : ℝ) (ha : a ∈ A) : ContinuousOn (fun s => g s a) J :=
    hg.comp (continuous_id.prod_mk continuous_const).continuousOn
      (fun _ hs => ⟨hs, ha⟩)
  have fi (s : ℝ) (hs : s ∈ J) : IntervalIntegrable (f s) volume 1 2 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h12]; exact hf s hs)
  have sub (u : ℝ) (hu : u ∈ J) : uIcc 0 u ⊆ J := by
    rw [uIcc_of_le hu.1]
    exact Icc_subset_Icc le_rfl hu.2
  have eq (u : ℝ) (hu : u ∈ J) :
      (∫ a in (1 : ℝ)..2, f u a) - (∫ a in (1 : ℝ)..2, f 0 a) =
        (∫ s in (0 : ℝ)..u, ∫ a in (1 : ℝ)..2, g s a) := by
    rw [← intervalIntegral.integral_sub (fi u hu) (fi 0 h0)]
    trans ∫ a in (1 : ℝ)..2, ∫ s in (0 : ℝ)..u, g s a
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le h12]
      intro a ha
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hd s (sub u hu hs) a ha)
        ((col a ha).mono (sub u hu)).intervalIntegrable).symm
    · have hi : Integrable (Function.uncurry g)
          ((volume.restrict (Icc 0 u)).prod (volume.restrict A)) := by
        rw [Measure.prod_restrict]
        exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
          (hg.mono (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans hu.2⟩, hx.2⟩))
      simpa only [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le h12,
        integral_Icc_eq_integral_Ioc] using (integral_integral_swap hi).symm
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hc : ContinuousOn (fun s => ∫ a in (1 : ℝ)..2, g s a) J := by
    simp only [intervalIntegral.integral_of_le h12, ← integral_Icc_eq_integral_Ioc]
    refine continuousOn_of_dominated (bound := fun _ => B)
      (fun s hs => (row s hs).aestronglyMeasurable measurableSet_Icc) ?_
      (integrable_const B) ?_
    · intro s hs
      filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
      exact hB (s,a) ⟨hs,ha⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
      exact col a ha
  haveI : Fact (t ∈ J) := ⟨ht⟩
  have h := intervalIntegral.integral_hasDerivWithinAt_right (s := J)
    (hc.mono (sub t ht)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact ⟨eq t ht, (h.add_const (∫ a in (1 : ℝ)..2, f 0 a)).congr
    (fun u hu => sub_eq_iff_eq_add.mp (eq u hu)) (sub_eq_iff_eq_add.mp (eq t ht)),
    (hc.mono (sub t ht)).intervalIntegrable⟩

def densityDtD (t a : ℝ) : ℝ := -(t^2/2 * pressureGradient t a)
def densityDtC (t a : ℝ) : ℝ := -(a * rate t a)

theorem weighted_continuity :
    ContinuousOn (Function.uncurry densityDtD) (J ×ˢ A) ∧
    ContinuousOn (Function.uncurry densityDtC) (J ×ˢ A) ∧
    ∀ t ∈ J, ContinuousOn (fun a => a * energyD t a) A ∧
      ContinuousOn (fun a => a * energyC t a) A := by
  have joint (x : ℝ × ℝ) (hx : x ∈ J ×ˢ A) :
      ContinuousAt (Function.uncurry densityDtD) x ∧ ContinuousAt (Function.uncurry densityDtC) x := by
    have ht := continuous_fst.continuousAt (x := x)
    have ha := continuous_snd.continuousAt (x := x)
    have hr : ContinuousAt (fun y : ℝ × ℝ => radius y.1 y.2) x :=
      ((ha.pow 2).add ((ht.pow 3).div_const 3)).sqrt
    have hp := (radius_domain x.1 x.2 (lt_of_lt_of_le zero_lt_one hx.2.1) hx.1.1).1
    have hn := ne_of_gt hp
    have h2 := pow_ne_zero 2 hn
    have h4 := pow_ne_zero 4 hn
    have hc : ContinuousAt (fun y : ℝ × ℝ => y.1^4/4+1) x :=
      ((ht.pow 4).div_const 4).add continuousAt_const
    constructor
    · exact ((ht.pow 2).div_const 2 |>.mul
        (((ht.neg.mul ha).div (hr.pow 2) h2).add ((hc.mul ha).div (hr.pow 4) h4))).neg
    · exact (ha.mul (((continuousAt_const.sub (hr.log hn)).sub
        ((ht.pow 3).div (hr.pow 2) h2)).add ((hc.mul (ht.pow 2)).div
          (continuousAt_const.mul (hr.pow 4)) (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) h4)))).neg
  refine ⟨fun x hx => (joint x hx).1.continuousWithinAt,
    fun x hx => (joint x hx).2.continuousWithinAt, ?_⟩
  intro t ht
  have sec (a : ℝ) (ha : a ∈ A) :
      ContinuousAt (fun b => b * energyD t b) a ∧
      ContinuousAt (fun b => b * energyC t b) a := by
    have h := lt_of_lt_of_le zero_lt_one ha.1
    have hn := ne_of_gt (radius_domain t a h ht.1).1
    have hr := (radius_derivatives t a h ht.1).2.continuousAt
    have hT := (temperature_derivatives t a h ht.1).2.continuousAt
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have hi : ContinuousAt initialTemperature a :=
      continuousAt_const.sub (continuousAt_const.div (continuousAt_const.mul
        (continuousAt_id.pow 2)) (mul_ne_zero h2 (pow_ne_zero 2 h.ne')))
    have hq : ContinuousAt (phase t) a := (continuousAt_const.add hT).sub hi
    have hu : ContinuousAt (radial t) a :=
      continuousAt_const.div (continuousAt_const.mul hr) (mul_ne_zero h2 hn)
    have hv : ContinuousAt (swirl t) a := continuousAt_const.div hr hn
    have hw : ContinuousAt (fun b : ℝ => 1/b) a := continuousAt_const.div continuousAt_id h.ne'
    exact ⟨continuousAt_id.mul ((hT.sub hq).add (((hu.pow 2).add (hv.pow 2)).div_const 2)),
      continuousAt_id.mul ((hi.sub hq).add ((hw.pow 2).div_const 2))⟩
  exact ⟨fun a ha => (sec a ha).1.continuousWithinAt,
    fun a ha => (sec a ha).2.continuousWithinAt⟩

theorem weighted_local (t a : ℝ) (ht : t ∈ J) (ha : a ∈ A) :
    HasDerivAt (fun s => a * energyD s a) (densityDtD t a) t ∧
    HasDerivAt (fun s => a * energyC s a) (densityDtC t a) t ∧
    HasDerivAt (fun b => -fluxD t b) (densityDtD t a) a := by
  have hap := lt_of_lt_of_le zero_lt_one ha.1
  obtain ⟨hu,hv⟩ := velocity_derivatives t a hap ht.1
  obtain ⟨hT,hp⟩ := temperature_derivatives t a hap ht.1
  have hq := (hT.const_add (1/4)).sub_const (initialTemperature a)
  have heD : DifferentiableAt ℝ (fun s => energyD s a) t :=
    ((hT.sub hq).add (((hu.pow 2).add (hv.pow 2)).div_const 2)).differentiableAt
  have heC : DifferentiableAt ℝ (fun s => energyC s a) t :=
    ((hq.const_sub (initialTemperature a)).add_const ((1/a)^2/2)).differentiableAt
  have hf : HasDerivAt (fluxD t) (t^2/2 * pressureGradient t a) a := by
    apply (hp.const_mul (t^2/2)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hap] with b hb
    exact (material_boundary_accounting t b hb ht.1).1
  have hd := heD.hasDerivAt.const_mul a
  have hc := heC.hasDerivAt.const_mul a
  rw [(coupled_D t a hap ht.1).2.2.2.2.2.2, hf.deriv] at hd
  rw [(coupled_C t a hap ht.1).2.2.2] at hc
  refine ⟨?_, ?_, hf.neg⟩
  · convert hd using 1
    unfold densityDtD
    field_simp
    ring
  · simpa only [densityDtC, mul_neg] using hc

theorem integrated_rates (t : ℝ) (ht : t ∈ J) :
    (∫ a in (1 : ℝ)..2, densityDtD t a) = powerD t ∧
    (∫ a in (1 : ℝ)..2, densityDtC t a) = -sink t ∧
    IntervalIntegrable (fun a => a * rate t a) volume 1 2 ∧
    IntervalIntegrable (fun a => a * energyD t a) volume 1 2 ∧
    IntervalIntegrable (fun a => a * energyC t a) volume 1 2 := by
  obtain ⟨hd,hc,he⟩ := weighted_continuity
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hd' : ContinuousOn (densityDtD t) A :=
    hd.comp (f := fun a : ℝ => (t,a)) (continuous_const.prod_mk continuous_id).continuousOn (fun _ ha => ⟨ht,ha⟩)
  have hc' : ContinuousOn (densityDtC t) A :=
    hc.comp (f := fun a : ℝ => (t,a)) (continuous_const.prod_mk continuous_id).continuousOn (fun _ ha => ⟨ht,ha⟩)
  have h : ∀ a ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun b => -fluxD t b) (densityDtD t a) a := by
    rw [uIcc_of_le h12]
    exact fun a ha => (weighted_local t a ht ha).2.2
  refine ⟨?_, intervalIntegral.integral_neg (f := fun a => a * rate t a), ?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h12]; exact hd'))]
    unfold powerD
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h12]
    simpa only [densityDtC, neg_neg] using hc'.neg
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h12]
    exact (he t ht).1
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h12]
    exact (he t ht).2

/-- Area factors and C pressure work on the thermodynamic rectangle of P2.
For C the radius map is the identity in the label and constant in time. -/
theorem annular_measure (t a : ℝ) (ht : t ∈ J) (ha : a ∈ A) :
    radius t a * deriv (radius t) a = a ∧
    a * deriv (fun b : ℝ => b) a = a ∧
    a * initialTemperature a * deriv (fun _ : ℝ => a) t = 0 ∧
    0 < rate t a ∧ 1/4 ≤ phase t a ∧ phase t a ≤ 1/2 ∧
    3/2 ≤ initialTemperature a ∧ 3/2 ≤ temperature t a := by
  have h := lt_of_lt_of_le zero_lt_one ha.1
  refine ⟨(coupled_D t a h ht.1).2.1, ?_, ?_,
    bounded_thermodynamic_domain t a ha.1 ha.2 ht.1 ht.2⟩
  · simp
  · rw [(coupled_C t a h ht.1).1, mul_zero]

theorem initial_integral : totalD 0 = totalC 0 ∧ powerD 0 = 0 := by
  constructor
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    intro a ha
    obtain ⟨_,hu,hv,hT,_⟩ := common_initial_data a (lt_of_lt_of_le zero_lt_one ha.1)
    simp [energyD, energyC, hu, hv, hT]
  · simp [powerD, fluxD, radial]

theorem annular_balance (t : ℝ) (ht : t ∈ J) :
    HasDerivWithinAt totalD (fluxD t 1 - fluxD t 2) J t ∧
    HasDerivWithinAt totalC (-sink t) J t ∧
    IntervalIntegrable powerD volume 0 t ∧ IntervalIntegrable sink volume 0 t ∧
    totalD t - totalD 0 = (∫ s in (0 : ℝ)..t, powerD s) ∧
    totalC t - totalC 0 = -(∫ s in (0 : ℝ)..t, sink s) ∧
    totalD t - totalC t = (∫ s in (0 : ℝ)..t, powerD s) + (∫ s in (0 : ℝ)..t, sink s) := by
  obtain ⟨hd,hc,he⟩ := weighted_continuity
  obtain ⟨d,dd,di⟩ := annular_transport (fun u a => a * energyD u a) densityDtD
    (fun s hs => (he s hs).1) hd (fun s hs a ha => (weighted_local s a hs ha).1) t ht
  obtain ⟨c,dc,ci⟩ := annular_transport (fun u a => a * energyC u a) densityDtC
    (fun s hs => (he s hs).2) hc (fun s hs a ha => (weighted_local s a hs ha).2.1) t ht
  have hD : EqOn (fun s => ∫ a in (1 : ℝ)..2, densityDtD s a) powerD (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact fun s hs => (integrated_rates s ⟨hs.1, hs.2.trans ht.2⟩).1
  have hC : EqOn (fun s => ∫ a in (1 : ℝ)..2, densityDtC s a) (fun s => -sink s)
      (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact fun s hs => (integrated_rates s ⟨hs.1, hs.2.trans ht.2⟩).2.1
  rw [(integrated_rates t ht).1] at dd
  rw [(integrated_rates t ht).2.1] at dc
  rw [intervalIntegral.integral_congr hD] at d
  rw [intervalIntegral.integral_congr hC, intervalIntegral.integral_neg] at c
  have iC : IntervalIntegrable (fun s => -sink s) volume 0 t :=
    intervalIntegrable_iff'.mpr ((intervalIntegrable_iff'.mp ci).congr_fun hC measurableSet_uIcc)
  have iD : IntervalIntegrable powerD volume 0 t :=
    intervalIntegrable_iff'.mpr ((intervalIntegrable_iff'.mp di).congr_fun hD measurableSet_uIcc)
  refine ⟨dd, dc, iD, ?_, d, c, ?_⟩
  · change IntervalIntegrable (-sink) volume 0 t at iC
    simpa only [neg_neg] using iC.neg
  · change totalD t - totalD 0 = _ at d
    change totalC t - totalC 0 = _ at c
    linarith [initial_integral.1]

end
end EnincaVortex.LatentRotating
````
