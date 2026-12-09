# JanusAudit/TimeChange — source et preuves en Markdown

[Source Lean](TimeChange.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `e13c7705201b4c14dfb585ea4fd24d839c8fcab8f3fcfe2e6976dff96f9a02e3`.
- Déclarations de ce fichier dans le catalogue : **8**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.time_change_first_hasDerivAt`
- `JanusAudit.time_change_second_hasDerivAt`
- `JanusAudit.time_change_hubble`
- `JanusAudit.dust_time_change_acceleration`
- `JanusAudit.time_change_deceleration`
- `JanusAudit.time_change_q_invariant_iff`
- `JanusAudit.time_change_nonlinear_counterexample`
- `JanusAudit.time_change_second_deriv`

## Portée enregistrée

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. Pointwise HasDerivAt a v at chi(t) and chi N at t imply derivative of a o chi is v\*N; no inverse, positivity or ODE. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews.

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. For t in open (l,r), first derivative data for a at chi(s) and chi at s throughout (l,r), plus HasDerivAt v acc at chi(t) and N dN at t, prove HasDerivAt of the actual derivative of a o chi with value acc\*N(t)^2+v(chi(t))\*dN. Uses neighbourhood equality; no inverse or ODE. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews.

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. Pointwise first derivative data and a(chi(t)) nonzero give H\_t=N\*H\_x. H is a defined quotient; time is not identified with observed proper time. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews.

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. Same interval and derivative data as second derivative theorem plus a(chi(t))^2\*acc=K prove A^2\*A\_double\_dot=K\*N(t)^2+A^2\*v(chi(t))\*dN. K is an abstract real; no division or sign restriction. ODE is an explicit premise, not derived from field equations. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews. acc denotes the derivative of auxiliary v; interpreting the premise as the original a ODE requires v=deriv a and differentiability of deriv a. Latest-support response: reports/research/20261125-time-change-32723f3/final-consolidation/response-to-supports.md.

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. Same interval and derivative data, v(chi(t)) and N(t) nonzero: actual composite q\_t=-a\*acc/v^2-a\*dN/(v\*N^2). Mathematical identity also permits a=0, while physical use requires a\>0. Stationary and degenerate-clock points excluded. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews.

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. Scalar corollary of the preceding differential formula: a,v,N nonzero imply q\_x-a\*dN/(v\*N^2)=q\_x iff dN=0. No derivative or global affine conclusion encoded in this algebraic statement. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews.

Derived clock-change obligation motivated by EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a). H,q definitions compared with ASS 363:139 (2018), corrected June 2018 PDF p.5 (12), DOI 10.1007/s10509-018-3365-3; historical PDF SHA256 f68fece1b103e0ef7757cd0e4c509425562cf5055285fbfd7358a2b4561f26c9. Exact scalar witness a(x)=x, chi(t)=t^2 at t=1: first clock derivative 2, composite second derivative 2, q\_t=-1/2 while q\_x=0. No field solution or empirical counterexample claimed. Physical identification of K, units, conservation (94), redshift and H(z) remain open. Candidate pending independent reviews.

Derived from EPJC 84:1226 (2024), PDF p.16 (92a),(96a); clock comparison with ASS 363:139 (2018), PDF p.5 (12). For t in (l,r), a differentiable at chi(s) and chi differentiable at s for all s in the interval, deriv a differentiable at chi(t), deriv chi differentiable at t: the actual second derivative of a o chi is a\_second(chi(t))\*chi\_prime(t)^2+a\_prime(chi(t))\*chi\_second(t). No inverse, positivity or ODE required. This specializes the auxiliary derivative fields to actual derivatives. No field-equation derivation, unit identification, conservation or empirical validation. Candidate pending independent reviews.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Conditional change-of-time audit. Source: Petit, Margnat, Zejli,
EPJC 84:1226 (2024), PDF p.16 (92a),(94),(96a); historical definitions
H and q: D'Agostini/Petit, ASS 363:139 (2018), PDF p.5 (12).
These are derived calculus statements, not a derivation of (96a).
x^0 = chi(t), N = d chi/dt, A(t) = a(chi(t)). K stays abstract.
See docs/JANUS-2024-TIME-CHANGE.md for units and physical limitations.
-/

namespace JanusAudit

/-- First derivative: no inverse clock, positivity or ODE is needed. -/
theorem time_change_first_hasDerivAt (a chi : ℝ → ℝ) (t v N : ℝ)
    (ha : HasDerivAt a v (chi t)) (hc : HasDerivAt chi N t) :
    HasDerivAt (fun s => a (chi s)) (v * N) t := by
  exact ha.comp t hc

/-- Actual second derivative of the composite. First derivative data hold
on an open interval, so the derivative function agrees locally with v(chi)*N.
Only pointwise derivative data for v and N are then needed. -/
theorem time_change_second_hasDerivAt (a v chi N : ℝ → ℝ)
    (l r t acc dN : ℝ) (ht : t ∈ Set.Ioo l r)
    (ha : ∀ s ∈ Set.Ioo l r, HasDerivAt a (v (chi s)) (chi s))
    (hc : ∀ s ∈ Set.Ioo l r, HasDerivAt chi (N s) s)
    (hv : HasDerivAt v acc (chi t)) (hN : HasDerivAt N dN t) :
    HasDerivAt (deriv (fun s => a (chi s)))
      (acc * N t ^ 2 + v (chi t) * dN) t := by
  have h := (hv.comp t (hc t ht)).mul hN
  have heq : deriv (fun s => a (chi s)) =ᶠ[nhds t]
      (fun s => v (chi s) * N s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (time_change_first_hasDerivAt a chi s (v (chi s)) (N s)
      (ha s hs) (hc s hs)).deriv
  convert h.congr_of_eventuallyEq heq using 1
  simp only [Function.comp_apply]
  ring

/-- Canonical specialization: both second derivatives are actual `deriv`
values, with differentiability premises excluding the default-value cases. -/
theorem time_change_second_deriv (a chi : ℝ → ℝ) (l r t : ℝ)
    (ht : t ∈ Set.Ioo l r)
    (ha : ∀ s ∈ Set.Ioo l r, DifferentiableAt ℝ a (chi s))
    (hc : ∀ s ∈ Set.Ioo l r, DifferentiableAt ℝ chi s)
    (haa : DifferentiableAt ℝ (deriv a) (chi t))
    (hcc : DifferentiableAt ℝ (deriv chi) t) :
    deriv (deriv (fun s => a (chi s))) t =
      deriv (deriv a) (chi t) * deriv chi t ^ 2 +
        deriv a (chi t) * deriv (deriv chi) t := by
  exact (time_change_second_hasDerivAt a (deriv a) chi (deriv chi)
    l r t (deriv (deriv a) (chi t)) (deriv (deriv chi) t) ht
    (fun s hs => (ha s hs).hasDerivAt) (fun s hs => (hc s hs).hasDerivAt)
    haa.hasDerivAt hcc.hasDerivAt).deriv

/-- The Hubble quotient scales by N. Nonzero scale factor is required
explicitly to keep the quotient's intended interpretation. -/
theorem time_change_hubble (a chi : ℝ → ℝ) (t v N : ℝ)
    (_ha0 : a (chi t) ≠ 0)
    (ha : HasDerivAt a v (chi t)) (hc : HasDerivAt chi N t) :
    deriv (fun s => a (chi s)) t / a (chi t) = N * (v / a (chi t)) := by
  rw [(time_change_first_hasDerivAt a chi t v N ha hc).deriv]
  ring

/-- The transformed dust ODE retains the clock acceleration term.
No division by scale factor, velocity, N or K occurs.
Here acc is the derivative of the auxiliary v. To interpret the premise
as the original ODE for a, specialize v = deriv a with differentiability
of deriv a, as in time_change_second_deriv. -/
theorem dust_time_change_acceleration (a v chi N : ℝ → ℝ)
    (l r t acc dN K : ℝ) (ht : t ∈ Set.Ioo l r)
    (ha : ∀ s ∈ Set.Ioo l r, HasDerivAt a (v (chi s)) (chi s))
    (hc : ∀ s ∈ Set.Ioo l r, HasDerivAt chi (N s) s)
    (hv : HasDerivAt v acc (chi t)) (hN : HasDerivAt N dN t)
    (hODE : a (chi t) ^ 2 * acc = K) :
    a (chi t) ^ 2 * deriv (deriv (fun s => a (chi s))) t =
      K * N t ^ 2 + a (chi t) ^ 2 * v (chi t) * dN := by
  rw [(time_change_second_hasDerivAt a v chi N l r t acc dN ht ha hc hv hN).deriv]
  rw [← hODE]
  ring

/-- The q correction is derived from actual derivatives. Nonzero N and v
exclude a degenerate clock and a stationary scale factor, respectively. -/
theorem time_change_deceleration (a v chi N : ℝ → ℝ)
    (l r t acc dN : ℝ) (ht : t ∈ Set.Ioo l r)
    (ha : ∀ s ∈ Set.Ioo l r, HasDerivAt a (v (chi s)) (chi s))
    (hc : ∀ s ∈ Set.Ioo l r, HasDerivAt chi (N s) s)
    (hv : HasDerivAt v acc (chi t)) (hN : HasDerivAt N dN t)
    (hv0 : v (chi t) ≠ 0) (hN0 : N t ≠ 0) :
    -(a (chi t) * deriv (deriv (fun s => a (chi s))) t) /
        (deriv (fun s => a (chi s)) t) ^ 2 =
      -(a (chi t) * acc) / v (chi t) ^ 2 -
        a (chi t) * dN / (v (chi t) * N t ^ 2) := by
  rw [(time_change_first_hasDerivAt a chi t (v (chi t)) (N t)
    (ha t ht) (hc t ht)).deriv]
  rw [(time_change_second_hasDerivAt a v chi N l r t acc dN ht ha hc hv hN).deriv]
  field_simp [hv0, hN0]
  ring

/-- Exact pointwise criterion for the correction in q to vanish.
Use the preceding differential theorem to instantiate these scalar data.
At a nonzero scale factor and nonzero v,N, invariance is equivalent to dN=0. -/
theorem time_change_q_invariant_iff (a v acc N dN : ℝ)
    (ha : a ≠ 0) (hv : v ≠ 0) (hN : N ≠ 0) :
    (-(a * acc) / v ^ 2 - a * dN / (v * N ^ 2) =
      -(a * acc) / v ^ 2) ↔ dN = 0 := by
  constructor
  · intro h
    have hz : a * dN / (v * N ^ 2) = 0 := by
      exact sub_eq_self.mp h
    have hp : a * dN = 0 := (div_eq_zero_iff).mp hz |>.resolve_right
      (mul_ne_zero hv (pow_ne_zero 2 hN))
    exact (mul_eq_zero.mp hp).resolve_left ha
  · intro h
    simp [h]

/-- Exact nonlinear-clock witness: a(x)=x and chi(t)=t^2 at t=1.
The clock derivative is 2, yet q changes from 0 to -1/2.
This is a scalar kinematic example, not a Janus field solution. -/
theorem time_change_nonlinear_counterexample :
    HasDerivAt (fun x : ℝ => x) 1 1 ∧
    HasDerivAt (deriv (fun x : ℝ => x)) 0 1 ∧
    HasDerivAt (fun t : ℝ => t ^ 2) 2 1 ∧
    HasDerivAt (deriv (fun t : ℝ => t ^ 2)) 2 1 ∧
    -((1 : ℝ) * deriv (deriv (fun t : ℝ => t ^ 2)) 1) /
        (deriv (fun t : ℝ => t ^ 2) 1) ^ 2 = -1 / 2 ∧
    -((1 : ℝ) * 0) / (1 : ℝ) ^ 2 = 0 ∧ (-1 / 2 : ℝ) ≠ 0 := by
  have hd : HasDerivAt (fun t : ℝ => t ^ 2) 2 1 := by
    simpa using hasDerivAt_pow 2 (1 : ℝ)
  have he : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
    funext t
    simp [deriv_pow]
  have hdd : HasDerivAt (deriv (fun t : ℝ => t ^ 2)) 2 1 := by
    rw [he]
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)
  have hid : deriv (fun x : ℝ => x) = fun _ => (1 : ℝ) := by
    funext x
    exact (hasDerivAt_id x).deriv
  have hidd : HasDerivAt (deriv (fun x : ℝ => x)) 0 1 := by
    rw [hid]
    exact hasDerivAt_const 1 1
  refine ⟨hasDerivAt_id 1, hidd, hd, hdd, ?_, ?_, ?_⟩
  · rw [hd.deriv, hdd.deriv]
    norm_num
  · norm_num
  · norm_num

end JanusAudit
````
