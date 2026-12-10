# JanusAudit/StaticMassCentral — source et preuves en Markdown

[Source Lean](StaticMassCentral.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `975b156c39195b7a059da0ef4c2507a3269488298a9f452b3d21bb0f4e8f622e`.
- Déclarations de ce fichier dans le catalogue : **12**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `JanusAudit.static_mass_deriv_of_equation`
- `JanusAudit.static_mass_eq_constant_add`
- `JanusAudit.static_mass_tendsto_zero_of_bound`
- `JanusAudit.static_mass_constant_zero`
- `JanusAudit.static_mass_eq_cubic_of_bound`
- `JanusAudit.static_mass_eq_geometricMass`
- `JanusAudit.static_mass_vacuum_of_bound`
- `JanusAudit.static_central_witness_mass`
- `JanusAudit.static_central_witness_limit`
- `JanusAudit.static_central_witness_unbounded`
- `JanusAudit.static_central_witness_contDiffOn`
- `JanusAudit.static_central_witness_temporal`

## Portée enregistrée

Derives HasDerivAt m\_geo (alpha\*rho\*c^2\*r^2/2) on (0,R) from the explicit temporal Einstein equation, using the existing geometric contraction; nu,lambda C2 on (0,R). Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

R\>0, nu,lambda C2 on (0,R), explicit temporal equation imply existence of C with m\_geo=C+alpha\*rho\*c^2\*r^3/6. No central condition assumed. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

A finite eventual upper bound B on exp(-lambda(r)) as r tends to 0 from the right implies m\_geo tends to zero, by positivity and a squeeze argument. No field equation or continuity at zero assumed. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

R\>0, m\_geo=C+a\*r^3 on (0,R), and finite eventual upper exponential bound imply C=0 by uniqueness of the derived right limit. This auxiliary result is composed with the independently proved primitive. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

R\>0, nu,lambda C2, explicit temporal equation and finite eventual upper exponential bound imply m\_geo=alpha\*rho\*c^2\*r^3/6 on (0,R); no integral or central limit assumed. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

Conditional equality with the integral geometricMass: previous closure assumptions, c nonzero, and alpha=8\*pi\*G/c^4. Reuses geometricMass\_eq; no new integral calculation. G and rho signs are mathematically unnecessary; includes physical G\>0,c\>0,rho\>=0. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

For rho=0 and any alpha,c, R\>0, nu,lambda C2, explicit temporal equation and central bound imply m\_geo=0 and exp(-lambda)=1 on (0,R). No division by rho or coupling calibration. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

Constructed lambda=-log(1+2/r), r\>0, yields m\_geo=-1. No full field solution asserted. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

Constructed singular witness has totalized m\_geo(0)=0 but right limit -1. Totalized endpoint evaluation does not impose central regularity. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

Constructed singular witness admits no finite eventual upper bound on exp(-lambda) near 0 from the right, since its mass limit is -1. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

Constructed lambda=-log(1+2/r) is C2 on every (0,R), without a central extension. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

Constructed nu=0, lambda=-log(1+2/r), rho=0 satisfies the temporal Einstein equation on (0,R), for any alpha,c. No other Einstein equation or full solution established. Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), p.19 (110a), p.20 (116)-(117), publisher PDF SHA256 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2. Audit Ricci convention of StaticEinstein. Hypotheses are those listed in this individual scope; the material equation, central bound and calibration are not inferred from the source. Identification of alpha with published chi is open. The singular witness is constructed for this audit, not attributed to the publication. Candidate pending two independent post-compilation reviews; no physical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import JanusAudit.StaticEinstein
import JanusAudit.GeometricMass
import Mathlib.Analysis.Calculus.MeanValue

/-!
Conditional central closure for EPJC 84:1226 (2024), p.19 (110a),
p.20 (116)-(117), DOI 10.1140/epjc/s10052-024-13569-w.
The explicit temporal field equation below is an assumption, not derived
from the published coupling chi. The central exponential bound is also
an explicit assumption; neither the integral nor its central limit is assumed.
See reports/research/janus/central-mass-175e2f82/REPORT.md.
-/
set_option linter.unnecessarySeqFocus false
namespace JanusAudit
open Filter Topology Set

/-- A regular angular section suffices for the radial equation. -/
noncomputable def staticMassPoint (r : ℝ) : Fin 4 → ℝ :=
  fun i => if i = 1 then r else if i = 2 then Real.pi / 2 else 0

/-- Actual temporal Einstein equation; alpha is independent of published chi. -/
def StaticMassEquation (nu lam : ℝ → ℝ) (R alpha rho c : ℝ) : Prop :=
  ∀ r ∈ Ioo 0 R,
    staticEinsteinOf nu lam (staticConnection nu lam) (staticMassPoint r) =
      alpha * rho * c^2

/-- Reuses the computed Einstein contraction; no new curvature calculation. -/
theorem static_mass_deriv_of_equation (nu lam : ℝ → ℝ) (R alpha rho c r : ℝ)
    (hn : ContDiffOn ℝ 2 nu (Ioo 0 R)) (hl : ContDiffOn ℝ 2 lam (Ioo 0 R))
    (he : StaticMassEquation nu lam R alpha rho c) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (staticGeometricMass lam) (alpha * rho * c^2 * r^2 / 2) r := by
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h := static_einstein_eq_mass_deriv nu lam (Ioo 0 R) isOpen_Ioo
    (staticMassPoint r) (by simpa [staticMassPoint] using hr) hn hl
    (by simpa [staticMassPoint] using hr.1)
    (by simpa [staticMassPoint, h21] using half_pos Real.pi_pos)
    (by simpa [staticMassPoint, h21] using half_lt_self Real.pi_pos)
  have he' := he r hr
  rw [he'] at h
  norm_num [staticMassPoint] at h
  have hd := static_geometric_mass_hasDerivAt lam r _
    ((hl.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
  have hm : deriv (staticGeometricMass lam) r = alpha * rho * c^2 * r^2 / 2 := by
    have hh := (eq_div_iff (pow_ne_zero 2 (ne_of_gt hr.1))).mp h
    linarith
  rw [← hm, hd.deriv]
  exact hd

/-- Integrating the differential equation leaves an arbitrary additive constant. -/
theorem static_mass_eq_constant_add (nu lam : ℝ → ℝ) (R alpha rho c : ℝ)
    (hR : 0 < R) (hn : ContDiffOn ℝ 2 nu (Ioo 0 R))
    (hl : ContDiffOn ℝ 2 lam (Ioo 0 R))
    (he : StaticMassEquation nu lam R alpha rho c) :
    ∃ C : ℝ, ∀ r ∈ Ioo 0 R,
      staticGeometricMass lam r = C + alpha * rho * c^2 * r^3 / 6 := by
  let f := fun r => staticGeometricMass lam r - alpha * rho * c^2 * r^3 / 6
  have hd (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt f 0 r := by
    have hp := (((hasDerivAt_id r).pow 3).const_mul (alpha * rho * c^2)).div_const 6
    convert (static_mass_deriv_of_equation nu lam R alpha rho c r hn hl he hr).sub hp using 1 <;>
      dsimp [f] <;> ring
  have hb : R / 2 ∈ Ioo (0 : ℝ) R := ⟨by linarith, by linarith⟩
  refine ⟨f (R/2), ?_⟩
  intro r hr
  have hh := (convex_Ioo (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) (C := 0) (by intros; simp) hb hr
  have hz : f r - f (R/2) = 0 := norm_le_zero_iff.mp (by simpa using hh)
  dsimp [f] at hz ⊢
  linarith

/-- A finite upper bound on the positive exponential implies a zero right limit. -/
theorem static_mass_tendsto_zero_of_bound (lam : ℝ → ℝ) (B : ℝ)
    (hB : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.exp (-lam r) ≤ B) :
    Tendsto (staticGeometricMass lam) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hlow : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * (1-B) / 2 ≤ staticGeometricMass lam r := by
    filter_upwards [hr, hB] with r hr hb
    dsimp [staticGeometricMass]
    nlinarith
  have hupp : ∀ᶠ r in 𝓝[>] (0 : ℝ), staticGeometricMass lam r ≤ r / 2 := by
    filter_upwards [hr] with r hr
    dsimp [staticGeometricMass]
    nlinarith [Real.exp_pos (-lam r)]
  have hlowlim : Tendsto (fun r : ℝ => r * (1-B) / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.mul_const (1-B)).div_const 2
  have hupprep : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.div_const (2 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlim hupprep hlow hupp

/-- Eliminates the integration constant using a derived, not assumed, central limit. -/
theorem static_mass_constant_zero (lam : ℝ → ℝ) (R a C B : ℝ) (hR : 0 < R)
    (hm : ∀ r ∈ Ioo 0 R, staticGeometricMass lam r = C + a * r^3)
    (hB : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.exp (-lam r) ≤ B) : C = 0 := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpoly : Tendsto (fun r : ℝ => C + a * r^3) (𝓝[>] 0) (𝓝 C) := by
    have h := (tendsto_const_nhds (x := C)).add ((tendsto_const_nhds (x := a)).mul
      (hid.pow 3))
    simpa using h
  have heq : (fun r : ℝ => C + a * r^3) =ᶠ[𝓝[>] 0] staticGeometricMass lam := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds]
      with r hr hrr
    exact (hm r ⟨hr, hrr⟩).symm
  exact tendsto_nhds_unique hpoly ((static_mass_tendsto_zero_of_bound lam B hB).congr' heq.symm)

/-- Closed cubic mass, with the exponential bound retained as a hypothesis. -/
theorem static_mass_eq_cubic_of_bound (nu lam : ℝ → ℝ) (R alpha rho c B : ℝ)
    (hR : 0 < R) (hn : ContDiffOn ℝ 2 nu (Ioo 0 R))
    (hl : ContDiffOn ℝ 2 lam (Ioo 0 R))
    (he : StaticMassEquation nu lam R alpha rho c)
    (hB : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.exp (-lam r) ≤ B) :
    ∀ r ∈ Ioo 0 R, staticGeometricMass lam r = alpha * rho * c^2 * r^3 / 6 := by
  obtain ⟨C, hC⟩ := static_mass_eq_constant_add nu lam R alpha rho c hR hn hl he
  have hz := static_mass_constant_zero lam R (alpha * rho * c^2 / 6) C B hR
    (by intro r hr; rw [hC r hr]; ring) hB
  intro r hr
  simpa [hz] using hC r hr

/-- Conditional identification with the already evaluated integral (117).
No positivity or division by rho is needed; c=0 is explicitly excluded. -/
theorem static_mass_eq_geometricMass (nu lam : ℝ → ℝ) (R alpha rho c G B : ℝ)
    (hR : 0 < R) (hc : c ≠ 0) (hn : ContDiffOn ℝ 2 nu (Ioo 0 R))
    (hl : ContDiffOn ℝ 2 lam (Ioo 0 R))
    (he : StaticMassEquation nu lam R alpha rho c)
    (hB : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.exp (-lam r) ≤ B)
    (ha : alpha = 8 * Real.pi * G / c^4) :
    ∀ r ∈ Ioo 0 R, staticGeometricMass lam r = geometricMass G rho c r := by
  intro r hr
  rw [static_mass_eq_cubic_of_bound nu lam R alpha rho c B hR hn hl he hB r hr,
    geometricMass_eq G rho c r hc, ha]
  field_simp [hc]
  <;> ring

/-- Vacuum is independent of calibration: zero density plus the central bound
forces zero mass and exp(-lambda)=1, for any alpha. -/
theorem static_mass_vacuum_of_bound (nu lam : ℝ → ℝ) (R alpha c B : ℝ)
    (hR : 0 < R) (hn : ContDiffOn ℝ 2 nu (Ioo 0 R))
    (hl : ContDiffOn ℝ 2 lam (Ioo 0 R))
    (he : StaticMassEquation nu lam R alpha 0 c)
    (hB : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.exp (-lam r) ≤ B) :
    ∀ r ∈ Ioo 0 R, staticGeometricMass lam r = 0 ∧ Real.exp (-lam r) = 1 := by
  intro r hr
  have hm := static_mass_eq_cubic_of_bound nu lam R alpha 0 c B hR hn hl he hB r hr
  simp only [mul_zero, zero_mul, zero_div] at hm
  refine ⟨hm, ?_⟩
  dsimp [staticGeometricMass] at hm
  have hz : r * (1 - Real.exp (-lam r)) = 0 := (div_eq_zero_iff).mp hm |>.resolve_right (by norm_num)
  have := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hr.1)
  linarith

/-- Constructed witness; not a published metric or a full field solution. -/
noncomputable def staticCentralWitnessLambda (r : ℝ) : ℝ := -Real.log (1 + 2/r)

theorem static_central_witness_mass (r : ℝ) (hr : 0 < r) :
    staticGeometricMass staticCentralWitnessLambda r = -1 := by
  have hp : 0 < 1 + 2/r := by positivity
  simp only [staticGeometricMass, staticCentralWitnessLambda, neg_neg, Real.exp_log hp]
  field_simp [ne_of_gt hr]

/-- The totalized value at zero differs from the right limit. -/
theorem static_central_witness_limit :
    staticGeometricMass staticCentralWitnessLambda 0 = 0 ∧
    Tendsto (staticGeometricMass staticCentralWitnessLambda) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
  refine ⟨by simp [staticGeometricMass], ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (static_central_witness_mass r hr).symm

/-- No finite upper bound on exp(-lambda) exists on a right neighbourhood. -/
theorem static_central_witness_unbounded :
    ¬ ∃ B : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.exp (-staticCentralWitnessLambda r) ≤ B := by
  rintro ⟨B, hB⟩
  have h := tendsto_nhds_unique static_central_witness_limit.2
    (static_mass_tendsto_zero_of_bound staticCentralWitnessLambda B hB)
  norm_num at h

/-- The singular witness is C2 on every punctured positive radial interval. -/
theorem static_central_witness_contDiffOn (R : ℝ) :
    ContDiffOn ℝ 2 staticCentralWitnessLambda (Ioo 0 R) := by
  have hi : ContDiffOn ℝ 2 (fun r : ℝ => 1 + 2/r) (Ioo 0 R) :=
    contDiffOn_const.add (contDiffOn_const.div contDiffOn_id
      (fun r hr => ne_of_gt hr.1))
  exact (hi.log (fun r hr => ne_of_gt (by
    have : 0 < r := hr.1
    positivity))).neg

/-- nu=0, lambda=-log(1+2/r), rho=0 satisfies the temporal equation only.
No assertion about the other Einstein components is made. -/
theorem static_central_witness_temporal (R alpha c : ℝ) :
    StaticMassEquation (fun _ => 0) staticCentralWitnessLambda R alpha 0 c := by
  intro r hr
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h := static_einstein_eq_mass_deriv (fun _ => 0) staticCentralWitnessLambda
    (Ioo 0 R) isOpen_Ioo (staticMassPoint r)
    (by simpa [staticMassPoint] using hr) contDiffOn_const
    (static_central_witness_contDiffOn R) (by simpa [staticMassPoint] using hr.1)
    (by simpa [staticMassPoint, h21] using half_pos Real.pi_pos)
    (by simpa [staticMassPoint, h21] using half_lt_self Real.pi_pos)
  have heq : staticGeometricMass staticCentralWitnessLambda =ᶠ[𝓝 r] (fun _ => (-1 : ℝ)) := by
    filter_upwards [eventually_gt_nhds hr.1] with x hx
    exact static_central_witness_mass x hx
  have hd : deriv (staticGeometricMass staticCentralWitnessLambda) r = 0 := by
    rw [heq.deriv_eq]
    exact deriv_const r (-1)
  simpa [staticMassPoint, hd] using h

end JanusAudit
````
