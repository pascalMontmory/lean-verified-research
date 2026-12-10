# JanusAudit/FLRWDivergence — source et preuves en Markdown

[Source Lean](FLRWDivergence.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `521d39dd97292176b09135db235629a66b85587f5c17a87a2d9aae1e22df7992`.
- Déclarations de ce fichier dans le catalogue : **8**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `JanusAudit.flrw_isotropic_partial_time`
- `JanusAudit.flrw_isotropic_gamma_time`
- `JanusAudit.flrw_isotropic_divergence_time_from_metric`
- `JanusAudit.flrw_isotropic_energy_balance`
- `JanusAudit.flrw_dust_divergence_iff_energy_deriv_zero`
- `JanusAudit.flrw_dust_divergence_iff_energy_constant_on_Ioo`
- `JanusAudit.flrw_radiation_pressure_witness`
- `JanusAudit.flrw_static_pressure_witness`

## Portée enregistrée

Actual coordinate partial derivatives: sum\_mu partial\_mu S^mu\_0 = eps\_prime under HasDerivAt eps, with S mixed homogeneous diag(eps,-P,-P,-P). No P derivative or metric premise. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D\>0 additionally required for +---; a\>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

Full double finite sum of the two connection terms equals 3\*(v/a)\*(eps+P). Algebraic helper using flrwGamma; totalized division at a=0 has no regular metric interpretation. Historical tested subcalculation reused, not a new discovery. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D\>0 additionally required for +---; a\>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

Full coordinate (1,1) divergence from flrwConnectionFromMetric and actual partial derivatives equals eps\_prime+3\*(a\_prime/a)\*(eps+P). HasDerivAt a and eps at p0 and nonzero a(p0),p1,sin(p2),D=1-k\*(p1)^2. No conservation premise, Friedmann equations, P derivative or a second derivative. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D\>0 additionally required for +---; a\>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

HasDerivAt of a^3\*eps with derivative a^3\*D0-3\*a^2\*a\_prime\*P from the full metric divergence. Same pointwise derivatives and regular chart as the bridge. No conservation assumed; pressure work retained. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D\>0 additionally required for +---; a\>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

For identically zero P, full temporal metric divergence vanishes iff deriv(a^3\*eps)=0, under pointwise differentiability of a,eps and the regular chart. a\_prime=0 allowed; does not infer P=0 from constancy. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D\>0 additionally required for +---; a\>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

For identically zero P on a nonempty open interval Ioo(l,r) with basepoint x0, temporal metric divergence vanishes everywhere iff a^3\*eps equals its value at x0 everywhere. Pointwise differentiability and nonzero a on I; fixed regular u,theta,k. Mean value theorem and local equality on the open interval; no endpoint or expansion nonvanishing assumptions. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D\>0 additionally required for +---; a\>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

Exact functional witness a(t)=t, eps(t)=1/t^4, P(t)=eps(t)/3, k=0. At every p with p0,p1,sin(p2) nonzero: D0=0 and deriv(t^3/t^4)=-1/t^2 !=0. Physical scale interpretation restricted to t\>0. Temporal component only; no field equation solution claimed. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D\>0 additionally required for +---; a\>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

Exact static witness a=eps=P=1,k=0 on regular spatial chart: D0=0, deriv(a^3\*eps)=0 and P=1!=0. Energy constancy with zero temporal divergence does not imply dust. No field equations imposed. Derived audit result from EPJC 84:1226 (2024), publisher PDF p.16 (92a); mixed isotropic source is an audit ansatz. D\>0 additionally required for +---; a\>0 for physical scale. No identification with matter or energy (94), no covariance formalization or empirical validation. Candidate pending two fresh independent reviews and explicit admission.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.FLRWCurvature
import Mathlib.Analysis.Calculus.MeanValue

/-!
Derived audit calculation from EPJC 84:1226 (2024), publisher PDF p.16 (92a),
SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
The mixed source diag(eps,-P,-P,-P) is an explicit audit ansatz, not an
identification of the Janus interaction tensor. The coordinate definition below
is the full contraction for a (1,1) field. No conservation or Friedmann constraint
is assumed in the divergence and balance identities. x is the coordinate x^0.
Only pointwise derivatives of a and eps are needed; P need not be differentiable.
Regular chart: a,u,sin(theta),1-k*u^2 nonzero; +--- additionally requires D>0.
The geometric interpretation normally takes a>0. No division by a' occurs.
The energy a^3*eps is NOT identified with the two-sector energy in (94).
Connection reuse: EnincaMath em-f56eef8a66875dc28b6bd6d637977801 v16;
source unchanged at BASE 8936e8b458949df50a9721a45f6faf7012835c1a.
-/

set_option linter.unnecessarySeqFocus false

namespace JanusAudit

noncomputable def flrwIsotropicMixedValue (eps P : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun i j => if i = j then ![eps, -P, -P, -P] i else 0

noncomputable def flrwIsotropicMixed (eps P : ℝ → ℝ) (p : Fin 4 → ℝ) :=
  flrwIsotropicMixedValue (eps (p 0)) (P (p 0))

/-- D_nu = partial_mu S^mu_nu + Gamma^mu_mu_lam S^lam_nu
    - Gamma^lam_mu_nu S^mu_lam. Both connection terms are summed in full. -/
noncomputable def flrwIsotropicDivergence (a eps P : ℝ → ℝ) (k : ℝ)
    (p : Fin 4 → ℝ) (nu : Fin 4) : ℝ :=
  (∑ mu : Fin 4, flrwPartial (fun q => flrwIsotropicMixed eps P q mu nu) p mu) +
    ∑ mu : Fin 4, ∑ lam : Fin 4,
      (flrwConnectionFromMetric a k p mu mu lam * flrwIsotropicMixed eps P p lam nu -
       flrwConnectionFromMetric a k p lam mu nu * flrwIsotropicMixed eps P p mu lam)

/-- Actual partial derivatives of the temporal column, including all four terms. -/
theorem flrw_isotropic_partial_time (eps P : ℝ → ℝ) (p : Fin 4 → ℝ)
    (e : ℝ) (he : HasDerivAt eps e (p 0)) :
    (∑ mu : Fin 4, flrwPartial (fun q => flrwIsotropicMixed eps P q mu 0) p mu) = e := by
  simpa [flrwPartial, flrwIsotropicMixed, flrwIsotropicMixedValue,
    Fin.sum_univ_succ, Fin.succ] using he.deriv

/-- Algebraic helper; off the regular chart this uses totalized division only.
Preserves the contraction tested in the historical support of 15:15 UTC. -/
theorem flrw_isotropic_gamma_time (a v u k s c eps P : ℝ) :
    (∑ mu : Fin 4, ∑ lam : Fin 4,
      (flrwGamma a v u k s c mu mu lam * flrwIsotropicMixedValue eps P lam 0 -
       flrwGamma a v u k s c lam mu 0 * flrwIsotropicMixedValue eps P mu lam)) =
      3 * (v / a) * (eps + P) := by
  simp [flrwGamma, flrwIsotropicMixedValue, Fin.sum_univ_succ]
  ring

/-- Complete metric-to-divergence bridge; the RHS is derived, not assumed. -/
theorem flrw_isotropic_divergence_time_from_metric
    (a eps P : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) (v e : ℝ)
    (ha : HasDerivAt a v (p 0)) (he : HasDerivAt eps e (p 0))
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hD : 1-k*(p 1)^2 ≠ 0) :
    flrwIsotropicDivergence a eps P k p 0 =
      e + 3 * (v / a (p 0)) * (eps (p 0) + P (p 0)) := by
  unfold flrwIsotropicDivergence
  rw [flrw_isotropic_partial_time eps P p e he,
    flrw_connection_from_metric a k p ha.differentiableAt ha0 hu hs hD, ha.deriv]
  exact congrArg (fun z => e + z)
    (flrw_isotropic_gamma_time (a (p 0)) v (p 1) k
      (Real.sin (p 2)) (Real.cos (p 2)) (eps (p 0)) (P (p 0)))

/-- Pressure work retained; no conservation premise. -/
theorem flrw_isotropic_energy_balance
    (a eps P : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ) (v e : ℝ)
    (ha : HasDerivAt a v (p 0)) (he : HasDerivAt eps e (p 0))
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hD : 1-k*(p 1)^2 ≠ 0) :
    HasDerivAt (fun t => a t ^ 3 * eps t)
      (a (p 0)^3 * flrwIsotropicDivergence a eps P k p 0 -
        3 * a (p 0)^2 * v * P (p 0)) (p 0) := by
  rw [flrw_isotropic_divergence_time_from_metric a eps P k p v e ha he ha0 hu hs hD]
  convert (ha.pow 3).mul he using 1
  field_simp [ha0]
  <;> ring

/-- Under P=0, temporal divergence zero iff the volume energy derivative is zero. -/
theorem flrw_dust_divergence_iff_energy_deriv_zero
    (a eps : ℝ → ℝ) (k : ℝ) (p : Fin 4 → ℝ)
    (ha : DifferentiableAt ℝ a (p 0)) (he : DifferentiableAt ℝ eps (p 0))
    (ha0 : a (p 0) ≠ 0) (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0)
    (hD : 1-k*(p 1)^2 ≠ 0) :
    flrwIsotropicDivergence a eps (fun _ => 0) k p 0 = 0 ↔
      deriv (fun t => a t^3 * eps t) (p 0) = 0 := by
  have hb := (flrw_isotropic_energy_balance a eps (fun _ => 0) k p
    (deriv a (p 0)) (deriv eps (p 0)) ha.hasDerivAt he.hasDerivAt ha0 hu hs hD).deriv
  simp only [mul_zero, sub_zero] at hb
  rw [hb, mul_eq_zero]
  simp [ha0]

/-- Dust equivalence on an open connected interval, with a fixed regular spatial chart.
No endpoint assumptions or division by the expansion rate. -/
theorem flrw_dust_divergence_iff_energy_constant_on_Ioo
    (a eps : ℝ → ℝ) (k u theta l r x0 : ℝ) (hx0 : x0 ∈ Set.Ioo l r)
    (ha : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ a x)
    (he : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ eps x)
    (ha0 : ∀ x ∈ Set.Ioo l r, a x ≠ 0)
    (hu : u ≠ 0) (hs : Real.sin theta ≠ 0) (hD : 1-k*u^2 ≠ 0) :
    (∀ x ∈ Set.Ioo l r,
      flrwIsotropicDivergence a eps (fun _ => 0) k ![x,u,theta,0] 0 = 0) ↔
    (∀ x ∈ Set.Ioo l r, a x^3 * eps x = a x0^3 * eps x0) := by
  have hi (x : ℝ) (hx : x ∈ Set.Ioo l r) :
      flrwIsotropicDivergence a eps (fun _ => 0) k ![x,u,theta,0] 0 = 0 ↔
        deriv (fun t => a t^3 * eps t) x = 0 :=
    flrw_dust_divergence_iff_energy_deriv_zero a eps k ![x,u,theta,0]
      (ha x hx) (he x hx) (ha0 x hx) hu hs hD
  constructor
  · intro h x hx
    have hz (y : ℝ) (hy : y ∈ Set.Ioo l r) :
        HasDerivAt (fun t => a t^3 * eps t) 0 y := by
      have hd := ((ha y hy).pow 3).mul (he y hy)
      simpa only [(hi y hy).mp (h y hy)] using hd.hasDerivAt
    have hb := (convex_Ioo l r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hz y hy).hasDerivWithinAt)
      (fun _ _ => (show ‖(0 : ℝ)‖ ≤ (0 : ℝ) by simp)) hx0 hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hb) (norm_nonneg _)))
  · intro h x hx
    apply (hi x hx).mpr
    have heq : (fun t => a t^3 * eps t) =ᶠ[nhds x] (fun _ => a x0^3 * eps x0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact h y hy
    rw [heq.deriv_eq]
    simp

/-- Exact pressure witness at every regular point with x^0 != 0:
a=t, eps=t^-4, P=eps/3. The temporal divergence vanishes, but energy varies.
For its physical reading restrict to t>0. No field equations are claimed. -/
theorem flrw_radiation_pressure_witness (p : Fin 4 → ℝ)
    (ht : p 0 ≠ 0) (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) :
    flrwIsotropicDivergence (fun t => t) (fun t => 1/t^4)
      (fun t => (1/t^4)/3) 0 p 0 = 0 ∧
    deriv (fun t : ℝ => t^3 * (1/t^4)) (p 0) = -1/(p 0)^2 ∧
    -1/(p 0)^2 ≠ 0 := by
  have ha : HasDerivAt (fun t : ℝ => t) 1 (p 0) := hasDerivAt_id (p 0)
  have he : HasDerivAt (fun t : ℝ => 1/t^4) (-4/(p 0)^5) (p 0) := by
    convert (hasDerivAt_const (p 0) (1:ℝ)).div (ha.pow 4) (pow_ne_zero 4 ht) using 1
    field_simp [ht]
    <;> ring
  have hd : flrwIsotropicDivergence (fun t => t) (fun t => 1/t^4)
      (fun t => (1/t^4)/3) 0 p 0 = 0 := by
    rw [flrw_isotropic_divergence_time_from_metric _ _ _ _ _ _ _ ha he ht hu hs (by simp)]
    field_simp [ht]
    <;> ring
  refine ⟨hd, ?_, div_ne_zero (by norm_num) (pow_ne_zero 2 ht)⟩
  have hb := (flrw_isotropic_energy_balance _ _ (fun t => (1/t^4)/3) 0 p
    1 (-4/(p 0)^5) ha he ht hu hs (by simp)).deriv
  rw [hb, hd]
  field_simp [ht]
  <;> ring

/-- Static witness: energy constancy plus zero temporal divergence does not imply dust. -/
theorem flrw_static_pressure_witness (p : Fin 4 → ℝ)
    (hu : p 1 ≠ 0) (hs : Real.sin (p 2) ≠ 0) :
    flrwIsotropicDivergence (fun _ => 1) (fun _ => 1) (fun _ => 1) 0 p 0 = 0 ∧
    deriv (fun _ : ℝ => (1:ℝ)^3 * 1) (p 0) = 0 ∧ (1:ℝ) ≠ 0 := by
  rw [flrw_isotropic_divergence_time_from_metric _ _ _ _ _ 0 0
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) (by norm_num) hu hs (by simp)]
  norm_num

end JanusAudit
````
