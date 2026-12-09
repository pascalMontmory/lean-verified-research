# SchwarzschildHilbert/FirstIntegralNonconstant — source et preuves en Markdown

[Source Lean](FirstIntegralNonconstant.lean) · [Formules et portée](../../docs/schwarzschild-hilbert.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `96baebfacf31ccdd8c10c8fead0631560ff2ff6a8dd18d6cdedf0a94192336a4`.
- Déclarations de ce fichier dans le catalogue : **3**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `SchwarzschildHilbert.zero_of_continuousOn_locally_constant_ne_zero`
- `SchwarzschildHilbert.eqOn_of_deriv_eq_zero_on_convex`
- `SchwarzschildHilbert.second_order_of_first_integral_nonconstant`

## Portée enregistrée

Internal topological helper on a preconnected real set I: continuous E with a zero witness and ambient local constancy near every nonzero point vanishes on I. The zero witness and local constancy are proved inside T2, not assumed in its contract.

Internal mean-value helper: on a convex real set S, pointwise differentiability and zero derivative imply equal function values for any two points of S. No global differentiability premise.

Internal scalar T2, NOTE v2 section 3: I open connected, D open order-connected, F C1 on D, u C2 on I, u(I) subset D, two distinct values on I, and (u prime)^2=F(u) on I imply u second=F prime(u)/2 throughout I. Stationary interiors included; no density, global regularity, local residual constancy, zero witness, or second-order equation added as a premise. Excludes T3, geodesic equivalence, horizon, global geometry and empirical claims.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Separation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.PushNeg

/-!
Internal real-analysis lemma T2, not a theorem printed by Droste.
Source: reports/research/schwarzschild-hilbert/
20261127-droste-turning-points-7dda538/consolidation-appui/NOTE.md,
version 2, section 3, lines 116-147. Contract and topological argument recovered
from 20261127-t2-reproducibility-4f98aca, without changing their hypotheses.
Historical motivation only: Droste (1917), pp.202-203, equations (10)-(14).
No T3, geodesic equivalence, global geometry or empirical claim is established.
Initiative: initiative-3ab154c5e59664fe62272535.
-/

namespace SchwarzschildHilbert

open Set Filter
open scoped Topology

def T2Statement : Prop :=
  ∀ (I D : Set ℝ) (F u : ℝ → ℝ),
    IsOpen I →
    IsConnected I →
    IsOpen D →
    Set.OrdConnected D →
    ContDiffOn ℝ 1 F D →
    ContDiffOn ℝ 2 u I →
    Set.MapsTo u I D →
    (∃ x ∈ I, ∃ y ∈ I, u x ≠ u y) →
    (∀ x ∈ I, (deriv u x) ^ 2 = F (u x)) →
    ∀ x ∈ I, deriv (deriv u) x = deriv F (u x) / 2

theorem zero_of_continuousOn_locally_constant_ne_zero
    {I : Set ℝ} {E : ℝ → ℝ}
    (hI : IsPreconnected I) (hE : ContinuousOn E I)
    (hzero : ∃ x ∈ I, E x = 0)
    (hlocal : ∀ x ∈ I, E x ≠ 0 →
      ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ V ⊆ I ∧
        ∀ y ∈ V, E y = E x) :
    ∀ x ∈ I, E x = 0 := by
  intro x hx
  by_contra hnx
  let S : Set ℝ := {y | y ∈ I ∧ E y = E x}
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hny : E y ≠ 0 := by
      rw [hy.2]
      exact hnx
    obtain ⟨V, hVo, hyV, hVI, hEV⟩ := hlocal y hy.1 hny
    apply Filter.mem_of_superset (hVo.mem_nhds hyV)
    intro z hz
    exact ⟨hVI hz, (hEV z hz).trans hy.2⟩
  have heq : Set.EqOn E (fun _ => E x) S := by
    intro y hy
    exact hy.2
  have hc : Set.EqOn E (fun _ => E x) (closure S ∩ I) :=
    heq.of_subset_closure (hE.mono (Set.inter_subset_right _ _)) continuousOn_const
      (fun _ hy => ⟨subset_closure hy, hy.1⟩) (Set.inter_subset_left _ _)
  have hIS : I ⊆ S :=
    hI.subset_of_closure_inter_subset hSopen ⟨x, hx, hx, rfl⟩
      (fun _ hy => ⟨hy.2, hc hy⟩)
  obtain ⟨z, hz, hEz⟩ := hzero
  exact hnx ((hIS hz).2.symm.trans hEz)


/-- Local mean-value consequence; no differentiability outside the convex set. -/
theorem eqOn_of_deriv_eq_zero_on_convex
    {S : Set ℝ} {u : ℝ → ℝ} (hS : Convex ℝ S)
    (hu : ∀ x ∈ S, DifferentiableAt ℝ u x)
    (hz : ∀ x ∈ S, deriv u x = 0)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : u y = u x := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hu
    (C := 0) (by intro z hzS; simp [hz z hzS]) hS hx hy
  have : ‖u y - u x‖ = 0 := le_antisymm (by simpa using h) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- T2 under exactly the archived contract; all four differential bridges are derived. -/
theorem second_order_of_first_integral_nonconstant : T2Statement := by
  intro I D F u hIo hIc hDo _hDc hF hu hmaps hnc henergy
  have hu' : ContDiffOn ℝ 1 (deriv u) I :=
    hu.deriv_of_isOpen hIo (by norm_num)
  have hud : ∀ x ∈ I, DifferentiableAt ℝ u x := fun x hx =>
    (hu.differentiableOn (by norm_num)).differentiableAt (hIo.mem_nhds hx)
  have hu'd : ∀ x ∈ I, DifferentiableAt ℝ (deriv u) x := fun x hx =>
    (hu'.differentiableOn (by norm_num)).differentiableAt (hIo.mem_nhds hx)
  have hFd : ∀ x ∈ D, DifferentiableAt ℝ F x := fun x hx =>
    (hF.differentiableOn (by norm_num)).differentiableAt (hDo.mem_nhds hx)
  let E : ℝ → ℝ := fun x => deriv (deriv u) x - deriv F (u x) / 2
  -- Bridge 1: continuity of the residual on I only.
  have hE : ContinuousOn E I :=
    (hu'.continuousOn_deriv_of_isOpen hIo (by norm_num)).sub
      (((hF.continuousOn_deriv_of_isOpen hDo (by norm_num)).comp
        hu.continuousOn hmaps).div_const 2)
  -- Bridge 2: differentiate an equality of germs, without dividing by u'.
  have hprod : ∀ x ∈ I, deriv u x * E x = 0 := by
    intro x hx
    have heq : (fun t => (deriv u t) ^ 2) =ᶠ[𝓝 x] (fun t => F (u t)) :=
      Filter.eventually_of_mem (hIo.mem_nhds hx) (fun t ht => henergy t ht)
    have hd := heq.deriv_eq
    have hl := (hu'd x hx).hasDerivAt.pow 2
    have hr := (hFd (u x) (hmaps hx)).hasDerivAt.comp x (hud x hx).hasDerivAt
    simp only [Function.comp_def] at hr
    rw [hl.deriv, hr.deriv] at hd
    dsimp [E]
    norm_num at hd
    nlinarith [hd]
  -- Bridge 3: on a ball where E is nonzero, u' vanishes and u is constant.
  have hlocal : ∀ x ∈ I, E x ≠ 0 →
      ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ V ⊆ I ∧
        ∀ y ∈ V, E y = E x := by
    intro x hx hnx
    have hn : ∀ᶠ y in 𝓝 x, E y ≠ 0 :=
      (hE.continuousAt (hIo.mem_nhds hx)).eventually_ne hnx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hIo.mem_nhds hx) hn)
    have hsub : Metric.ball x ε ⊆ I := fun y hy => (hball hy).1
    have hz : ∀ y ∈ Metric.ball x ε, deriv u y = 0 := by
      intro y hy
      exact (mul_eq_zero.mp (hprod y (hsub hy))).resolve_right (hball hy).2
    have hdd : ∀ y ∈ Metric.ball x ε, deriv (deriv u) y = 0 := by
      intro y hy
      have hg : deriv u =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) (fun z hzB => hz z hzB)
      simpa using hg.deriv_eq
    have hxc : x ∈ Metric.ball x ε := Metric.mem_ball_self hε
    refine ⟨Metric.ball x ε, Metric.isOpen_ball, hxc, hsub, ?_⟩
    intro y hy
    have hyx : u y = u x := eqOn_of_deriv_eq_zero_on_convex (convex_ball x ε)
      (fun z hzB => hud z (hsub hzB)) hz hxc hy
    dsimp [E]
    rw [hdd y hy, hdd x hxc, hyx]
  -- Bridge 4: nonconstancy and the mean-value theorem produce a moving point.
  have hzero : ∃ x ∈ I, E x = 0 := by
    have hmove : ∃ x ∈ I, deriv u x ≠ 0 := by
      by_contra hn
      push_neg at hn
      obtain ⟨x, hx, y, hy, hxy⟩ := hnc
      exact hxy (eqOn_of_deriv_eq_zero_on_convex hIc.isPreconnected.convex hud hn hy hx)
    obtain ⟨x, hx, hdx⟩ := hmove
    exact ⟨x, hx, (mul_eq_zero.mp (hprod x hx)).resolve_left hdx⟩
  have hall := zero_of_continuousOn_locally_constant_ne_zero hIc.isPreconnected hE hzero hlocal
  intro x hx
  exact sub_eq_zero.mp (hall x hx)

-- Elaborated witness against the complete archived contract.
example : SchwarzschildHilbert.T2Statement :=
  SchwarzschildHilbert.second_order_of_first_integral_nonconstant

end SchwarzschildHilbert
````
