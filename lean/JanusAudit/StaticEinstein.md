# JanusAudit/StaticEinstein — source et preuves en Markdown

[Source Lean](StaticEinstein.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `9f25ad986a41040dd5596401c61efbcfb8f36dfdb1d82c51641b97476e477da1`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `JanusAudit.static_geometric_mass_hasDerivAt`
- `JanusAudit.static_einstein_gamma`
- `JanusAudit.static_ricci_from_metric_eq`
- `JanusAudit.static_einstein_from_metric`
- `JanusAudit.static_einstein_eq_mass_deriv`

## Portée enregistrée

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. HasDerivAt lambda l r; derives m\_geo prime=(1-exp(-lambda)+r\*exp(-lambda)\*l)/2 for m\_geo=r\*(1-exp(-lambda))/2. No identification with the integral geometricMass.

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. Actual derivatives nu prime=n, lambda prime=l, nu second=nn at r; r!=0, sin(theta)!=0. Contracts coordinate Ricci of computed Gamma into E00 mixed and derives (1-exp(-lambda))/r^2+exp(-lambda)\*l/r. No curvature value is assumed.

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. Neighbourhood differentiability of nu,lambda and nonvanishing r,sin(theta); transfers the full coordinate Ricci formula from actual metric connection to computed Gamma using proved eventual equality, including differentiated terms.

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. Open J, r in J, nu and lambda C2 on J, r\>0 and 0\<theta\<pi. Builds regular neighbourhood and proves mixed temporal Einstein from the actual metric equals (1-exp(-lambda))/r^2+exp(-lambda)\*lambda prime/r.

Derived from EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117); coordinates x0,r,theta,phi; +--- on regular chart. Ricci convention explicitly defined in staticRicciOf. Coordinate formulas, no manifold/covariance or physical validation. Open J, r in J, nu and lambda C2 on J, r\>0 and 0\<theta\<pi. Actual metric Einstein equals 2\*deriv staticGeometricMass/r^2. Neither Einstein nor its value is an assumption; central condition, coupling and identification with (117) remain open.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.StaticConnection

/-! Curvature and mass identity derived from EPJC 2024 p.19 (110a), p.20 (116).
See StaticConnection.lean and docs/JANUS-2024-STATIC-EINSTEIN.md for source and limits. -/
set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false
namespace JanusAudit
open Filter Topology

/-- R_mn = d_i Gamma^i_mn - d_n Gamma^i_mi
+ Gamma^i_ij Gamma^j_mn - Gamma^i_nj Gamma^j_mi. -/
noncomputable def staticRicciOf
    (conn : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (p : Fin 4 → ℝ) (m n : Fin 4) : ℝ :=
  ∑ i : Fin 4,
    (flrwPartial (fun q => conn q i m n) p i -
     flrwPartial (fun q => conn q i m i) p n +
     ∑ j : Fin 4, (conn p i i j * conn p j m n - conn p i n j * conn p j m i))

/-- Full scalar contraction and mixed temporal component; no target value in definition. -/
noncomputable def staticEinsteinOf (nu lam : ℝ → ℝ)
    (conn : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (∑ j : Fin 4, staticInverse (nu (p 1)) (lam (p 1)) (p 1)
    (Real.sin (p 2)) 0 j * staticRicciOf conn p j 0) -
  (∑ i : Fin 4, ∑ j : Fin 4, staticInverse (nu (p 1)) (lam (p 1)) (p 1)
    (Real.sin (p 2)) i j * staticRicciOf conn p i j) / 2

noncomputable def staticGeometricMass (lam : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * (1 - Real.exp (-lam r)) / 2

theorem static_geometric_mass_hasDerivAt (lam : ℝ → ℝ) (r l : ℝ)
    (hl : HasDerivAt lam l r) :
    HasDerivAt (staticGeometricMass lam)
      ((1 - Real.exp (-lam r) + r * Real.exp (-lam r) * l) / 2) r := by
  convert ((hasDerivAt_id r).mul (hl.neg.exp.const_sub 1)).div_const 2 using 1 <;>
    (try funext x) <;> dsimp [staticGeometricMass] <;> ring

/-- Einstein contraction of the computed connection, using actual derivatives. -/
theorem static_einstein_gamma (nu lam : ℝ → ℝ) (p : Fin 4 → ℝ) (n l nn : ℝ)
    (hn : HasDerivAt nu n (p 1)) (hl : HasDerivAt lam l (p 1))
    (hnn : HasDerivAt (deriv nu) nn (p 1))
    (hr : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) :
    staticEinsteinOf nu lam (staticGammaField nu lam) p =
      (1 - Real.exp (-lam (p 1))) / (p 1)^2 +
        Real.exp (-lam (p 1)) * l / (p 1) := by
  have h00 := ((hn.exp.mul hnn).div (hl.exp.const_mul 2)
    (mul_ne_zero (by norm_num) (Real.exp_ne_zero _))).deriv
  have hrr := ((hasDerivAt_id (p 1)).neg.div hl.exp (Real.exp_ne_zero _)).deriv
  have hrrs := (((hasDerivAt_id (p 1)).mul_const ((Real.sin (p 2))^2)).neg.div
    hl.exp (Real.exp_ne_zero _)).deriv
  dsimp only [id] at hrr hrrs
  have hcot := ((Real.hasDerivAt_cos (p 2)).div (Real.hasDerivAt_sin (p 2)) hs).deriv
  have hsc := ((Real.hasDerivAt_sin (p 2)).mul (Real.hasDerivAt_cos (p 2))).deriv
  simp [staticEinsteinOf, staticInverse, Matrix.diagonal, staticRicciOf,
    flrwPartial, staticGammaField, staticGamma, Fin.sum_univ_succ, Function.update]
  rw [h00, hnn.deriv, hrr, hrrs, hcot, hsc, hn.deriv, hl.deriv, Real.exp_neg]
  field_simp [hr, hs, Real.exp_ne_zero]
  ring_nf

/-- Transfer curvature, including differentiated connection terms, on a neighbourhood. -/
theorem static_ricci_from_metric_eq (nu lam : ℝ → ℝ) (p : Fin 4 → ℝ)
    (hreg : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ nu (q 1) ∧
      DifferentiableAt ℝ lam (q 1) ∧ q 1 ≠ 0 ∧ Real.sin (q 2) ≠ 0)
    (m n : Fin 4) :
    staticRicciOf (staticConnection nu lam) p m n =
      staticRicciOf (staticGammaField nu lam) p m n := by
  have he : staticConnection nu lam =ᶠ[𝓝 p] staticGammaField nu lam := by
    filter_upwards [hreg] with q hq
    exact static_connection_from_metric nu lam q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hp := he.eq_of_nhds
  have hd (i j k d : Fin 4) :
      flrwPartial (fun q => staticConnection nu lam q i j k) p d =
      flrwPartial (fun q => staticGammaField nu lam q i j k) p d := by
    apply flrw_partial_congr
    filter_upwards [he] with q hq
    exact congrFun (congrFun (congrFun hq i) j) k
  simp only [staticRicciOf, hd, hp]

/-- Local C² hypotheses supply every required actual derivative and neighbourhood.
J need only be open: positive radius and regular angle are required at p. -/
theorem static_einstein_from_metric (nu lam : ℝ → ℝ) (J : Set ℝ)
    (hJ : IsOpen J) (p : Fin 4 → ℝ) (hp : p 1 ∈ J)
    (hnC : ContDiffOn ℝ 2 nu J) (hlC : ContDiffOn ℝ 2 lam J)
    (hr : 0 < p 1) (ht : 0 < p 2) (htpi : p 2 < Real.pi) :
    staticEinsteinOf nu lam (staticConnection nu lam) p =
      (1 - Real.exp (-lam (p 1))) / (p 1)^2 +
        Real.exp (-lam (p 1)) * deriv lam (p 1) / (p 1) := by
  have hI : J ∈ 𝓝 (p 1) := hJ.mem_nhds hp
  have hnd : DifferentiableOn ℝ nu J := hnC.differentiableOn (by norm_num)
  have hld : DifferentiableOn ℝ lam J := hlC.differentiableOn (by norm_num)
  have hnnC : ContDiffOn ℝ 1 (deriv nu) J := hnC.deriv_of_isOpen hJ (by norm_num)
  have hnnd : DifferentiableOn ℝ (deriv nu) J := hnnC.differentiableOn (by norm_num)
  have hs : Real.sin (p 2) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht htpi)
  have hreg : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ nu (q 1) ∧
      DifferentiableAt ℝ lam (q 1) ∧ q 1 ≠ 0 ∧ Real.sin (q 2) ≠ 0 := by
    have hnq := (continuous_apply 1).continuousAt.tendsto.eventually
      (hnd.eventually_differentiableAt hI)
    have hlq := (continuous_apply 1).continuousAt.tendsto.eventually
      (hld.eventually_differentiableAt hI)
    have hrq : ∀ᶠ q : Fin 4 → ℝ in 𝓝 p, q 1 ≠ 0 := (continuous_apply 1).continuousAt.eventually_ne (ne_of_gt hr)
    have hsq : ∀ᶠ q : Fin 4 → ℝ in 𝓝 p, Real.sin (q 2) ≠ 0 := (Real.continuous_sin.comp (continuous_apply 2)).continuousAt.eventually_ne hs
    filter_upwards [hnq, hlq, hrq, hsq] with q hn hl hqr hqs
    exact ⟨hn, hl, hqr, hqs⟩
  have he : staticEinsteinOf nu lam (staticConnection nu lam) p =
      staticEinsteinOf nu lam (staticGammaField nu lam) p := by
    simp only [staticEinsteinOf, static_ricci_from_metric_eq nu lam p hreg]
  rw [he]
  exact static_einstein_gamma nu lam p _ _ _
    (hnd.differentiableAt hI).hasDerivAt (hld.differentiableAt hI).hasDerivAt
    (hnnd.differentiableAt hI).hasDerivAt (ne_of_gt hr) hs

/-- The geometric mass derivative is identified only after computing Einstein. -/
theorem static_einstein_eq_mass_deriv (nu lam : ℝ → ℝ) (J : Set ℝ)
    (hJ : IsOpen J) (p : Fin 4 → ℝ) (hp : p 1 ∈ J)
    (hnC : ContDiffOn ℝ 2 nu J) (hlC : ContDiffOn ℝ 2 lam J)
    (hr : 0 < p 1) (ht : 0 < p 2) (htpi : p 2 < Real.pi) :
    staticEinsteinOf nu lam (staticConnection nu lam) p =
      2 * deriv (staticGeometricMass lam) (p 1) / (p 1)^2 := by
  rw [static_einstein_from_metric nu lam J hJ p hp hnC hlC hr ht htpi]
  have hl := ((hlC.differentiableOn (by norm_num)).differentiableAt
    (hJ.mem_nhds hp)).hasDerivAt
  rw [(static_geometric_mass_hasDerivAt lam (p 1) _ hl).deriv]
  field_simp [ne_of_gt hr]
  ring

end JanusAudit
````
