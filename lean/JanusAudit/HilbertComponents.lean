import JanusAudit.HilbertVolume

/-!
EPJC 84:1226 (2024), p.15, second equality of (84).
Component extraction from the already proved directional product rule.
The convention is contraction over ALL ordered index pairs. A normalized
symmetric probe is (Eij + Eji)/2, including i = j. For i != j the independent
coordinate direction Eij + Eji is twice this probe.
Only pointwise matrix derivatives are treated; no functional variation,
matter equations, boundary terms or physical signature are inferred.
-/

namespace JanusAudit

open scoped BigOperators

/-- Dual probe for a symmetric component under the ordered-pair contraction. -/
noncomputable def hilbertComponentProbe {n : Type*} [DecidableEq n]
    (i j : n) : Matrix n n ℝ :=
  fun a b => (if a = i then if b = j then (1 / 2 : ℝ) else 0 else 0) +
    (if a = j then if b = i then (1 / 2 : ℝ) else 0 else 0)

/-- A single independent symmetric coordinate changes each selected entry by one. -/
def hilbertIndependentProbe {n : Type*} [DecidableEq n]
    (i j : n) : Matrix n n ℝ :=
  fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0

/-- The exact diagonal/off-diagonal normalization, with no distinctness omitted. -/
theorem hilbert_independent_probe_eq {n : Type*} [DecidableEq n] (i j : n) :
    hilbertIndependentProbe i j =
      (if i = j then (1 : ℝ) else 2) • hilbertComponentProbe i j := by
  ext a b
  simp only [hilbertIndependentProbe, hilbertComponentProbe, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs <;> norm_num <;> simp_all

/-- The probe is a valid symmetric direction, including diagonal indices. -/
theorem hilbert_component_probe_symmetric {n : Type*} [DecidableEq n] (i j : n) :
    (hilbertComponentProbe i j).transpose = hilbertComponentProbe i j := by
  ext a b
  simp only [Matrix.transpose_apply, hilbertComponentProbe]
  split_ifs <;> simp_all

/-- Exact trace extraction before imposing symmetry; both entries are retained. -/
theorem hilbert_trace_component_probe {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i j : n) :
    Matrix.trace (A * hilbertComponentProbe i j) = (A i j + A j i) / 2 := by
  classical
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, hilbertComponentProbe,
    mul_add, Finset.sum_add_distrib, mul_ite]
  ring

/-- Conditional component form of (84), with a genuine material derivative.
Symmetry is assumed for N, and transferred to its inverse by a library theorem.
The derivative premise is about L only, not about the claimed Hilbert identity. -/
theorem hilbert_material_component {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℝ) (hN : N.det ≠ 0) (hs : N.transpose = N)
    (L : Matrix n n ℝ → ℝ) (i j : n) (dL : ℝ)
    (hL : HasDerivAt (fun t : ℝ => L (N + t • hilbertComponentProbe i j)) dL 0) :
    -2 * (hilbertVolume N)⁻¹ *
        deriv (fun t : ℝ => hilbertVolume (N + t • hilbertComponentProbe i j) *
          L (N + t • hilbertComponentProbe i j)) 0 =
      L N * N⁻¹ i j - 2 * dL := by
  have hi : N⁻¹.transpose = N⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs]
  have hij : N⁻¹ j i = N⁻¹ i j := congrArg (fun M : Matrix n n ℝ => M i j) hi
  rw [hilbert_material_deriv N (hilbertComponentProbe i j) hN L dL hL,
    hilbert_trace_component_probe, hij]
  congr 2
  exact add_self_div_two _

/-- Ordered-pair contraction; this is not a metric inner product. -/
noncomputable def hilbertPair {n : Type*} [Fintype n]
    (A H : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, A i j * H i j

/-- The normalized probes span every symmetric variation. -/
theorem hilbert_symmetric_decomposition {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (hs : H.transpose = H) :
    H = ∑ i, ∑ j, H i j • hilbertComponentProbe i j := by
  ext a b
  have hab : H b a = H a b := congrArg (fun M : Matrix n n ℝ => M a b) hs
  simp [hilbertComponentProbe, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_ite, hab]
  ring

/-- Coefficients of ONE linear material differential, not unrelated derivatives. -/
noncomputable def hilbertMaterialCoefficients {n : Type*} [DecidableEq n]
    (ell : (Matrix n n ℝ) →ₗ[ℝ] ℝ) : Matrix n n ℝ :=
  fun i j => ell (hilbertComponentProbe i j)

/-- Representation of a linear functional on the symmetric subspace. -/
theorem hilbert_linear_representation {n : Type*} [Fintype n] [DecidableEq n]
    (ell : (Matrix n n ℝ) →ₗ[ℝ] ℝ) (H : Matrix n n ℝ)
    (hs : H.transpose = H) :
    ell H = hilbertPair (hilbertMaterialCoefficients ell) H := by
  conv_lhs => rw [hilbert_symmetric_decomposition H hs]
  simp [hilbertPair, hilbertMaterialCoefficients, map_sum, mul_comm]

/-- The coefficients are symmetric by construction. -/
theorem hilbert_coefficients_symmetric {n : Type*} [DecidableEq n]
    (ell : (Matrix n n ℝ) →ₗ[ℝ] ℝ) :
    (hilbertMaterialCoefficients ell).transpose = hilbertMaterialCoefficients ell := by
  ext i j
  change ell (hilbertComponentProbe j i) = ell (hilbertComponentProbe i j)
  congr 1
  ext a b
  simp only [hilbertComponentProbe, add_comm]

/-- On symmetric directions the trace equals the ordered-pair contraction. -/
theorem hilbert_trace_eq_pair {n : Type*} [Fintype n]
    (A H : Matrix n n ℝ) (hs : H.transpose = H) :
    Matrix.trace (A * H) = hilbertPair A H := by
  have hh (i j : n) : H j i = H i j :=
    congrArg (fun M : Matrix n n ℝ => M i j) hs
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, hilbertPair, hh]

/-- A symmetric representative is unique; antisymmetric parts are excluded. -/
theorem hilbert_symmetric_representative_unique {n : Type*} [Fintype n] [DecidableEq n]
    (A C : Matrix n n ℝ) (hA : A.transpose = A) (hC : C.transpose = C)
    (h : ∀ H : Matrix n n ℝ, H.transpose = H → hilbertPair A H = hilbertPair C H) :
    A = C := by
  ext i j
  have ha : A j i = A i j := congrArg (fun M : Matrix n n ℝ => M i j) hA
  have hc : C j i = C i j := congrArg (fun M : Matrix n n ℝ => M i j) hC
  have he := h (hilbertComponentProbe i j) (hilbert_component_probe_symmetric i j)
  rw [← hilbert_trace_eq_pair _ _ (hilbert_component_probe_symmetric i j),
    ← hilbert_trace_eq_pair _ _ (hilbert_component_probe_symmetric i j),
    hilbert_trace_component_probe, hilbert_trace_component_probe, ha, hc,
    add_self_div_two, add_self_div_two] at he
  exact he

/-- Constructed Hilbert representative for the local material differential. -/
noncomputable def hilbertTensor {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℝ) (L : Matrix n n ℝ → ℝ)
    (ell : (Matrix n n ℝ) →ₗ[ℝ] ℝ) : Matrix n n ℝ :=
  fun i j => L N * N⁻¹ i j - 2 * hilbertMaterialCoefficients ell i j

/-- Existence and uniqueness for ALL symmetric directions from a common linear
material derivative. This premise is weaker than Frechet differentiability,
but stronger than the existence of unrelated directional derivatives.
No derivative of the volume or formula for the resulting tensor is a premise. -/
theorem hilbert_material_tensor_unique {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℝ) (hN : N.det ≠ 0) (hs : N.transpose = N)
    (L : Matrix n n ℝ → ℝ) (ell : (Matrix n n ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ H : Matrix n n ℝ, H.transpose = H →
      HasDerivAt (fun t : ℝ => L (N + t • H)) (ell H) 0) :
    (hilbertTensor N L ell).transpose = hilbertTensor N L ell ∧
    (∀ H : Matrix n n ℝ, H.transpose = H →
      -2 * (hilbertVolume N)⁻¹ *
        deriv (fun t : ℝ => hilbertVolume (N + t • H) * L (N + t • H)) 0 =
          hilbertPair (hilbertTensor N L ell) H) ∧
    (∀ T : Matrix n n ℝ, T.transpose = T →
      (∀ H : Matrix n n ℝ, H.transpose = H →
        -2 * (hilbertVolume N)⁻¹ *
          deriv (fun t : ℝ => hilbertVolume (N + t • H) * L (N + t • H)) 0 =
            hilbertPair T H) → T = hilbertTensor N L ell) := by
  have hinv : N⁻¹.transpose = N⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs]
  have ht : (hilbertTensor N L ell).transpose = hilbertTensor N L ell := by
    ext i j
    have hi := congrArg (fun M : Matrix n n ℝ => M i j) hinv
    have hq := congrArg (fun M : Matrix n n ℝ => M i j)
      (hilbert_coefficients_symmetric ell)
    change N⁻¹ j i = N⁻¹ i j at hi
    change hilbertMaterialCoefficients ell j i = hilbertMaterialCoefficients ell i j at hq
    simp only [Matrix.transpose_apply, hilbertTensor, hi, hq]
  have hp (H : Matrix n n ℝ) (hH : H.transpose = H) :
      -2 * (hilbertVolume N)⁻¹ *
        deriv (fun t : ℝ => hilbertVolume (N + t • H) * L (N + t • H)) 0 =
          hilbertPair (hilbertTensor N L ell) H := by
    rw [hilbert_material_deriv N H hN L (ell H) (hL H hH),
      hilbert_trace_eq_pair _ _ hH, hilbert_linear_representation ell H hH]
    simp only [hilbertPair, hilbertTensor, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
  refine ⟨ht, hp, ?_⟩
  intro T hT hrep
  apply hilbert_symmetric_representative_unique T _ hT ht
  intro H hH
  exact (hrep H hH).symm.trans (hp H hH)

/-- Frechet differentiability supplies the common directional derivative used above.
Matrices are written as finite functions here, choosing the product supremum norm. -/
theorem hilbert_material_direction_of_fderiv {n : Type*} [Fintype n] [DecidableEq n]
    (N H : n → n → ℝ) (L : (n → n → ℝ) → ℝ)
    (ell : (n → n → ℝ) →L[ℝ] ℝ) (hL : HasFDerivAt L ell N) :
    HasDerivAt (fun t : ℝ => L (N + t • H)) (ell H) 0 := by
  have hp : HasDerivAt (fun t : ℝ => N + t • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add N
  simpa only [Function.comp_apply] using
    hL.comp_hasDerivAt_of_eq 0 hp (by simp)

/-- The old witness material function as an actual linear map. -/
def hilbertWitnessDifferential : (Matrix (Fin 4) (Fin 4) ℝ) →ₗ[ℝ] ℝ where
  toFun := hilbertWitnessL
  map_add' := by intro A B; simp only [hilbertWitnessL, Matrix.add_apply]; ring
  map_smul' := by
    intro c A
    simp only [hilbertWitnessL, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The witness satisfies the common derivative contract, in every matrix direction. -/
theorem hilbert_witness_common_derivative (H : Matrix (Fin 4) (Fin 4) ℝ) :
    HasDerivAt (fun t : ℝ => hilbertWitnessL (hilbertWitnessN + t • H))
      (hilbertWitnessDifferential H) 0 := by
  have he : (fun t : ℝ => hilbertWitnessL (hilbertWitnessN + t • H)) =
      (fun t : ℝ => hilbertWitnessL hilbertWitnessN + t * hilbertWitnessL H) := by
    funext t
    simp only [hilbertWitnessL, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he]
  simpa only [one_mul, hilbertWitnessDifferential, LinearMap.coe_mk, AddHom.coe_mk]
    using ((hasDerivAt_id (0 : ℝ)).mul_const (hilbertWitnessL H)).const_add
      (hilbertWitnessL hilbertWitnessN)

/-- Component-level discriminant: tensor component -1, independent contraction -2.
The inverse is verified by multiplication, not supplied as a hypothesis. -/
theorem hilbert_witness_tensor_components :
    hilbertTensor hilbertWitnessN hilbertWitnessL hilbertWitnessDifferential 0 1 = -1 ∧
    hilbertPair (hilbertTensor hilbertWitnessN hilbertWitnessL hilbertWitnessDifferential)
      hilbertWitnessH = -2 := by
  have hi : hilbertWitnessN⁻¹ =
      !![(1/3 : ℝ), 1/3, 0, 0; 1/3, -2/3, 0, 0;
        0, 0, -1, 0; 0, 0, 0, -1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff,
        Fin.sum_univ_succ, hilbertWitnessN]
  simp only [hilbertPair, hilbertTensor, hi]
  norm_num [hilbertMaterialCoefficients, hilbertWitnessDifferential,
    hilbertComponentProbe, hilbertWitnessL, hilbertWitnessN,
    hilbertWitnessH, Fin.sum_univ_succ]

end JanusAudit
