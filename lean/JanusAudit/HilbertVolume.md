# JanusAudit/HilbertVolume — source et preuves en Markdown

[Source Lean](HilbertVolume.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `79c59051b6c816f63d06d0ba2cf6e64313bd4b5df56c893c6c0b818fbdeb68f0`.
- Déclarations de ce fichier dans le catalogue : **13**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `JanusAudit.hilbert_det_hasDerivAt`
- `JanusAudit.hilbert_det_eventually_ne_zero`
- `JanusAudit.hilbert_inv_sqrt_abs_hasDerivAt`
- `JanusAudit.hilbert_volume_eq`
- `JanusAudit.hilbert_volume_hasDerivAt_coefficient`
- `JanusAudit.hilbert_material_deriv_coefficient`
- `JanusAudit.hilbert_witness_determinant`
- `JanusAudit.hilbert_witness_symmetric_offdiagonal`
- `JanusAudit.hilbert_witness_volume_hasDerivAt`
- `JanusAudit.hilbert_det_coefficient_trace`
- `JanusAudit.hilbert_volume_hasDerivAt`
- `JanusAudit.hilbert_material_deriv`
- `JanusAudit.hilbert_witness_material`

## Portée enregistrée

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. Finite real matrices N,H of arbitrary finite size: actual derivative of det(N+t H) at zero equals the explicit signed permutation coefficient C(N,H). No symmetry or nondegeneracy needed. Identification with det(N)\*trace(N inverse H) is supplied separately by hilbert\_det\_coefficient\_trace under det N nonzero.

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. If det N is nonzero, det(N+t H) remains nonzero in a neighborhood of zero; derived from determinant differentiability, not assumed globally.

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. Scalar analytic helper: HasDerivAt f d x and f(x) nonzero imply derivative of 1/sqrt(abs(f)) equals -d/(2\*f(x)\*sqrt(abs(f(x)))). Both sign components treated; singular point excluded.

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. Algebraic normalization sqrt(abs(det(N inverse))) = 1/sqrt(abs(det N)). Lean inverse operations are totalized; the equality at singular matrices has no physical interpretation.

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. Starting from inverse-matrix volume and det N nonzero, derivative at zero is -mu(N)\*C(N,H)/(2 det N). All matrix directions retained. This coefficient-form theorem does not itself express the trace; hilbert\_volume\_hasDerivAt supplies it. No Frechet derivative, component Hilbert tensor or full equation (84) certified.

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. Pointwise matrix material L with its actual directional derivative dL at zero and det N nonzero: -2/mu times derivative of mu L equals L(N)\*C(N,H)/det N -2\*dL. Other fields are fixed parameters, metric derivatives absent from this contract. No functional action, matter equations, boundary terms or cross-metric dependence inferred.

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. Audit witness N=\[\[2,1,0,0\],\[1,-1,0,0\],\[0,0,-1,0\],\[0,0,0,-1\]\], H01=H10=1, other entries zero: determinant along the whole path equals -(2+(1+t)^2). Not a published Janus matter model.

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. The two explicit witness matrices are symmetric and every diagonal entry of H is zero. No signature theorem claimed.

EPJC 84:1226 (2024), p.15, second equality of (84), preparatory obligation. For the explicit symmetric off-diagonal witness, actual inverse-determinant volume derivative is -1/(3 sqrt 3) at zero. Refutes diagonal-only coverage of variations; no physical counterexample to Janus.

EPJC 84:1226 (2024), p.15, second equality of (84). Finite real square matrices, det N nonzero: explicit Leibniz derivative coefficient C(N,H)=det N \* trace(N inverse H). Derived by column replacement and inverse cancellation; no derivative identity assumed. Symmetry is not needed; singular matrices excluded.

EPJC 84:1226 (2024), p.15, second equality of (84). First target directional identity from mu(N)=sqrt(abs(det(N inverse))): det N nonzero implies HasDerivAt(t -\> mu(N+tH)) (-mu(N)\*trace(N inverse H)/2) 0. Arbitrary finite real square matrices, all directions retained, either nonzero determinant sign. Metric application restricts to symmetric 4x4 N,H. No field or functional equation.

EPJC 84:1226 (2024), p.15, second equality of (84). Second target directional identity: det N nonzero and HasDerivAt(t -\> L(N+tH)) dL 0 imply -2/mu(N)\*deriv(t -\> mu(N+tH)\*L(N+tH)) 0=L(N)\*trace(N inverse H)-2\*dL. The volume derivative is proved, not assumed. Material variables, independent jets and other metric fixed; L is a function of matrix entries only, with no metric derivatives. No component extraction, Frechet/functional derivative or full action variation.

EPJC 84:1226 (2024), p.15, second equality of (84). Audit construction with fixed covector v=(1,1,0,0), L(M)=M00+M01+M10+M11=v transpose M v. For the symmetric off-diagonal witness N,H, L(N+tH)=3+2t, derivative of mu\*L at zero=1/sqrt(3), and normalized derivative=-2. Both volume and material terms are nonzero. Dimensionless test, no Janus matter model, signature or full field solution certified.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
Preparatory obligation for EPJC 84:1226 (2024), p.15, second equality of (84).
N represents the inverse metric and H an arbitrary matrix direction.
The polynomial derivative below is computed from the determinant itself.
No field equation or prescribed volume derivative is assumed. Nondegeneracy
is required for the trace formula. Symmetry is only needed for metric use.
-/
namespace JanusAudit

open scoped BigOperators
open Filter
open scoped Topology

/-- Explicit Leibniz coefficient of the determinant along N + t H. -/
noncomputable def hilbertDetCoefficient {n : Type*} [Fintype n] [DecidableEq n]
    (N H : Matrix n n ℝ) : ℝ :=
  ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) *
    ∑ i : n, (∏ j in Finset.univ.erase i, N (σ j) j) * H (σ i) i

/-- Actual directional derivative, with all matrix entries retained. -/
theorem hilbert_det_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (N H : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ => (N + t • H).det) (hilbertDetCoefficient N H) 0 := by
  classical
  have entry (σ : Equiv.Perm n) (i : n) :
      HasDerivAt (fun t : ℝ => N (σ i) i + t * H (σ i) i) (H (σ i) i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H (σ i) i)).const_add (N (σ i) i)
  have prod (σ : Equiv.Perm n) :=
    HasDerivAt.finset_prod (u := Finset.univ) (fun i _ => entry σ i)
  have total := HasDerivAt.sum (u := Finset.univ)
    (fun σ _ => (prod σ).const_mul (Equiv.Perm.sign σ : ℝ))
  simpa [Matrix.det_apply', Matrix.add_apply, Matrix.smul_apply,
    hilbertDetCoefficient, smul_eq_mul] using total

/-- Jacobi's coefficient, proved by replacing one column at a time. -/
theorem hilbert_det_coefficient_trace {n : Type*} [Fintype n] [DecidableEq n]
    (N H : Matrix n n ℝ) (hN : N.det ≠ 0) :
    hilbertDetCoefficient N H = N.det * Matrix.trace (N⁻¹ * H) := by
  classical
  have columns : hilbertDetCoefficient N H =
      ∑ i, (N.updateColumn i (fun k => H k i)).det := by
    unfold hilbertDetCoefficient
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [Matrix.updateColumn_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    exact (Matrix.updateColumn_ne (M := N) (Finset.ne_of_mem_erase hj)).symm
  rw [columns, Matrix.trace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh : (fun k => H k i) = (fun k => ∑ j, (N⁻¹ * H) j i • N k j) := by
    funext k
    have he := congrArg (fun M : Matrix n n ℝ => M k i)
      (Matrix.mul_nonsing_inv_cancel_left N H (isUnit_iff_ne_zero.mpr hN))
    simpa [Matrix.mul_apply, smul_eq_mul, mul_comm] using he.symm
  rw [hh, Matrix.det_updateColumn_sum, smul_eq_mul, mul_comm]
  rfl

/-- Nondegeneracy is preserved locally, rather than assumed along the whole path. -/
theorem hilbert_det_eventually_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (N H : Matrix n n ℝ) (hN : N.det ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, (N + t • H).det ≠ 0 := by
  exact (hilbert_det_hasDerivAt N H).continuousAt.eventually_ne (by simpa using hN)

/-- Scalar analytic step, valid on either nonzero sign component. -/
theorem hilbert_inv_sqrt_abs_hasDerivAt (f : ℝ → ℝ) (d x : ℝ)
    (hf : HasDerivAt f d x) (hx : f x ≠ 0) :
    HasDerivAt (fun t => (Real.sqrt |f t|)⁻¹)
      (-(Real.sqrt |f x|)⁻¹ * d / (2 * f x)) x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · have he : ∀ᶠ t in 𝓝 x, f t < 0 := hf.continuousAt.eventually (Iio_mem_nhds hn)
    have ha : HasDerivAt (fun t => |f t|) (-d) x :=
      hf.neg.congr_of_eventuallyEq (he.mono (fun t ht => abs_of_neg ht))
    have hs : Real.sqrt |f x| ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (abs_pos.2 hx))
    have hd := (ha.sqrt (abs_ne_zero.2 hx)).inv hs
    convert hd using 1
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg hn]
    field_simp
    ring
  · have he : ∀ᶠ t in 𝓝 x, 0 < f t := hf.continuousAt.eventually (Ioi_mem_nhds hp)
    have ha : HasDerivAt (fun t => |f t|) d x :=
      hf.congr_of_eventuallyEq (he.mono (fun t ht => abs_of_pos ht))
    have hs : Real.sqrt |f x| ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (abs_pos.2 hx))
    have hd := (ha.sqrt (abs_ne_zero.2 hx)).inv hs
    convert hd using 1
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hp]
    field_simp
    ring
    simp_all

/-- The volume is defined from the inverse matrix, as required by (84). -/
noncomputable def hilbertVolume {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℝ) : ℝ := Real.sqrt |N⁻¹.det|

/-- Algebraic normalization; physical use still requires a nonzero determinant. -/
theorem hilbert_volume_eq {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℝ) : hilbertVolume N = (Real.sqrt |N.det|)⁻¹ := by
  simp [hilbertVolume, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, Real.sqrt_inv]

/-- Volume derivative with the explicit polynomial coefficient. -/
theorem hilbert_volume_hasDerivAt_coefficient {n : Type*} [Fintype n] [DecidableEq n]
    (N H : Matrix n n ℝ) (hN : N.det ≠ 0) :
    HasDerivAt (fun t : ℝ => hilbertVolume (N + t • H))
      (-hilbertVolume N * hilbertDetCoefficient N H / (2 * N.det)) 0 := by
  have hd := hilbert_inv_sqrt_abs_hasDerivAt
    (fun t : ℝ => (N + t • H).det) (hilbertDetCoefficient N H) 0
    (hilbert_det_hasDerivAt N H) (by simpa using hN)
  simpa [hilbert_volume_eq] using hd

/-- Product rule with a material function on matrices; other variables are parameters.
No dependence on metric derivatives is represented in this finite-dimensional contract. -/
theorem hilbert_material_deriv_coefficient {n : Type*} [Fintype n] [DecidableEq n]
    (N H : Matrix n n ℝ) (hN : N.det ≠ 0) (L : Matrix n n ℝ → ℝ) (dL : ℝ)
    (hL : HasDerivAt (fun t : ℝ => L (N + t • H)) dL 0) :
    -2 * (hilbertVolume N)⁻¹ *
        deriv (fun t : ℝ => hilbertVolume (N + t • H) * L (N + t • H)) 0 =
      L N * hilbertDetCoefficient N H / N.det - 2 * dL := by
  have hv : hilbertVolume N ≠ 0 := by
    rw [hilbert_volume_eq]
    exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (abs_pos.2 hN)))
  rw [((hilbert_volume_hasDerivAt_coefficient N H hN).mul hL).deriv]
  simp only [zero_smul, add_zero]
  field_simp
  ring

/-- First target identity: the volume derivative is derived from its definition. -/
theorem hilbert_volume_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (N H : Matrix n n ℝ) (hN : N.det ≠ 0) :
    HasDerivAt (fun t : ℝ => hilbertVolume (N + t • H))
      (-hilbertVolume N * Matrix.trace (N⁻¹ * H) / 2) 0 := by
  convert hilbert_volume_hasDerivAt_coefficient N H hN using 1
  rw [hilbert_det_coefficient_trace N H hN]
  field_simp
  ring

/-- Second target identity, with the material directional derivative explicit.
Metric derivatives, field variations and variations of the other metric are absent. -/
theorem hilbert_material_deriv {n : Type*} [Fintype n] [DecidableEq n]
    (N H : Matrix n n ℝ) (hN : N.det ≠ 0) (L : Matrix n n ℝ → ℝ) (dL : ℝ)
    (hL : HasDerivAt (fun t : ℝ => L (N + t • H)) dL 0) :
    -2 * (hilbertVolume N)⁻¹ *
        deriv (fun t : ℝ => hilbertVolume (N + t • H) * L (N + t • H)) 0 =
      L N * Matrix.trace (N⁻¹ * H) - 2 * dL := by
  rw [hilbert_material_deriv_coefficient N H hN L dL hL,
    hilbert_det_coefficient_trace N H hN]
  field_simp
  ring

/-- Exact off-diagonal audit witness; not a matter model attributed to the publication. -/
def hilbertWitnessN : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 1, 0, 0; 1, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

def hilbertWitnessH : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Both symmetric off-diagonal entries vary: the linear determinant term is -2 t. -/
theorem hilbert_witness_determinant (t : ℝ) :
    (hilbertWitnessN + t • hilbertWitnessH).det = -(2 + (1 + t)^2) := by
  simp [Matrix.det_succ_row_zero, Matrix.det_fin_three, Fin.sum_univ_succ,
    Matrix.submatrix_apply, hilbertWitnessN, hilbertWitnessH, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.succAbove]
  ring

/-- The witness is symmetric and its direction has no diagonal contribution. -/
theorem hilbert_witness_symmetric_offdiagonal :
    hilbertWitnessN.transpose = hilbertWitnessN ∧
    hilbertWitnessH.transpose = hilbertWitnessH ∧
    (∀ i, hilbertWitnessH i i = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hilbertWitnessN, Matrix.transpose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hilbertWitnessH, Matrix.transpose_apply]
  · intro i
    fin_cases i <;> norm_num [hilbertWitnessH]

/-- Nonzero volume variation in a direction invisible to diagonal-only checks. -/
theorem hilbert_witness_volume_hasDerivAt :
    HasDerivAt (fun t : ℝ => hilbertVolume (hilbertWitnessN + t • hilbertWitnessH))
      (-(Real.sqrt 3)⁻¹ / 3) 0 := by
  have hd : HasDerivAt (fun t : ℝ => (hilbertWitnessN + t • hilbertWitnessH).det)
      (-2) 0 := by
    simp only [hilbert_witness_determinant]
    convert ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).const_add 2).neg using 1
    norm_num
  have hc : hilbertDetCoefficient hilbertWitnessN hilbertWitnessH = -2 :=
    (hilbert_det_hasDerivAt hilbertWitnessN hilbertWitnessH).unique hd
  have hn : hilbertWitnessN.det = -3 := by
    have h := hilbert_witness_determinant 0
    norm_num at h ⊢
    exact h
  have hv := hilbert_volume_hasDerivAt_coefficient hilbertWitnessN hilbertWitnessH
    (by rw [hn]; norm_num)
  convert hv using 1
  rw [hilbert_volume_eq, hn, hc]
  norm_num
  ring

/-- Audit matter function vᵀ M v with fixed covector v=(1,1,0,0).
This is a test construction, not a material model specified by Janus. -/
def hilbertWitnessL (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  M 0 0 + M 0 1 + M 1 0 + M 1 1

/-- The nonconstant material witness tests both contributions and both off-diagonal entries. -/
theorem hilbert_witness_material :
    (∀ t : ℝ, hilbertWitnessL (hilbertWitnessN + t • hilbertWitnessH) = 3 + 2 * t) ∧
    HasDerivAt (fun t : ℝ => hilbertVolume (hilbertWitnessN + t • hilbertWitnessH) *
      hilbertWitnessL (hilbertWitnessN + t • hilbertWitnessH)) (Real.sqrt 3)⁻¹ 0 ∧
    -2 * (hilbertVolume hilbertWitnessN)⁻¹ *
      deriv (fun t : ℝ => hilbertVolume (hilbertWitnessN + t • hilbertWitnessH) *
        hilbertWitnessL (hilbertWitnessN + t • hilbertWitnessH)) 0 = -2 := by
  have hl : ∀ t : ℝ,
      hilbertWitnessL (hilbertWitnessN + t • hilbertWitnessH) = 3 + 2 * t := by
    intro t
    norm_num [hilbertWitnessL, hilbertWitnessN, hilbertWitnessH, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hd : HasDerivAt
      (fun t : ℝ => hilbertWitnessL (hilbertWitnessN + t • hilbertWitnessH)) 2 0 := by
    simp only [hl]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 3
  have hn : hilbertWitnessN.det = -3 := by
    have h := hilbert_witness_determinant 0
    norm_num at h ⊢
    exact h
  have hv : hilbertVolume hilbertWitnessN = (Real.sqrt 3)⁻¹ := by
    rw [hilbert_volume_eq, hn]
    norm_num
  have hl0 : hilbertWitnessL hilbertWitnessN = 3 := by simpa using hl 0
  have hp : HasDerivAt
      (fun t : ℝ => hilbertVolume (hilbertWitnessN + t • hilbertWitnessH) *
        hilbertWitnessL (hilbertWitnessN + t • hilbertWitnessH)) (Real.sqrt 3)⁻¹ 0 := by
    convert hilbert_witness_volume_hasDerivAt.mul hd using 1
    simp only [hl, zero_smul, add_zero, mul_zero, hv, hl0]
    ring
  refine ⟨hl, hp, ?_⟩
  rw [hp.deriv, hv]
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp

end JanusAudit
````
