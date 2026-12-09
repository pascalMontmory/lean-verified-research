import JanusAudit.HilbertComponents

/-!
Audit construction for src-2024-epjc, PDF/printed p.14 (80), p.15 (84)-(89).
N,M are independent inverse matrices; D=mu(N)*F(mu(M)/mu(N)).
This is a local matrix calculation, not specified Janus matter or an action theorem.
-/
namespace JanusAudit
open scoped BigOperators

noncomputable def hilbertBiDensity {n : Type*} [Fintype n] [DecidableEq n]
    (F : ℝ → ℝ) (N M : Matrix n n ℝ) : ℝ :=
  hilbertVolume N * F (hilbertVolume M / hilbertVolume N)

/-- Genuine simultaneous derivative; only the scalar derivative of F is assumed. -/
theorem hilbert_bivolume_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (N M H K : Matrix n n ℝ) (hN : N.det ≠ 0) (hM : M.det ≠ 0)
    (F : ℝ → ℝ) (d : ℝ)
    (hF : HasDerivAt F d (hilbertVolume M / hilbertVolume N)) :
    HasDerivAt (fun t : ℝ => hilbertBiDensity F (N + t • H) (M + t • K))
      (-hilbertVolume N / 2 *
        ((F (hilbertVolume M / hilbertVolume N) - hilbertVolume M / hilbertVolume N * d) *
          Matrix.trace (N⁻¹ * H)) -
       hilbertVolume M / 2 * (d * Matrix.trace (M⁻¹ * K))) 0 := by
  have hv : hilbertVolume N ≠ 0 := by
    rw [hilbert_volume_eq]
    exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (abs_pos.2 hN)))
  have hg := hilbert_volume_hasDerivAt N H hN
  have hh := hilbert_volume_hasDerivAt M K hM
  have hq := hh.div hg (by simpa using hv)
  have hf0 : HasDerivAt F d
      (hilbertVolume (M + (0 : ℝ) • K) / hilbertVolume (N + (0 : ℝ) • H)) := by
    simpa using hF
  have hf := hf0.comp (0 : ℝ) hq
  have hd := hg.mul hf
  simp only [zero_smul, add_zero] at hd
  convert hd using 1
  simp only [Function.comp_apply, zero_smul, add_zero]
  field_simp
  ring

/-- Both symmetric representatives, with normalization by their OWN volumes.
The contraction counts all ordered pairs; there is no off-diagonal convention change. -/
theorem hilbert_bivolume_representatives {n : Type*} [Fintype n] [DecidableEq n]
    (N M H K : Matrix n n ℝ) (hN : N.det ≠ 0) (hM : M.det ≠ 0)
    (hsN : N.transpose = N) (hsM : M.transpose = M)
    (hsH : H.transpose = H) (hsK : K.transpose = K)
    (F : ℝ → ℝ) (d : ℝ)
    (hF : HasDerivAt F d (hilbertVolume M / hilbertVolume N)) :
    let A := (F (hilbertVolume M / hilbertVolume N) -
      hilbertVolume M / hilbertVolume N * d) • N⁻¹
    let B := d • M⁻¹
    A.transpose = A ∧ B.transpose = B ∧
    HasDerivAt (fun t : ℝ => hilbertBiDensity F (N + t • H) (M + t • K))
      (-hilbertVolume N / 2 * hilbertPair A H -
        hilbertVolume M / 2 * hilbertPair B K) 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_smul, Matrix.transpose_nonsing_inv, hsN]
  · rw [Matrix.transpose_smul, Matrix.transpose_nonsing_inv, hsM]
  · convert hilbert_bivolume_hasDerivAt N M H K hN hM F d hF using 1
    rw [hilbert_trace_eq_pair _ _ hsH, hilbert_trace_eq_pair _ _ hsK]
    simp only [hilbertPair, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum]

/-- Exact cancellation for F(q)=Cq, excluding the totalized zero denominator. -/
theorem hilbert_bivolume_linear_density {n : Type*} [Fintype n] [DecidableEq n]
    (N M : Matrix n n ℝ) (hN : N.det ≠ 0) (C : ℝ) :
    hilbertBiDensity (fun q => C * q) N M = C * hilbertVolume M := by
  have hv : hilbertVolume N ≠ 0 := by
    rw [hilbert_volume_eq]
    exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (abs_pos.2 hN)))
  unfold hilbertBiDensity
  field_simp

/-- The witness has zero N contribution and the full nonzero-capable M contribution. -/
theorem hilbert_bivolume_linear_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (N M H K : Matrix n n ℝ) (hN : N.det ≠ 0) (hM : M.det ≠ 0) (C : ℝ) :
    HasDerivAt
      (fun t : ℝ => hilbertBiDensity (fun q => C * q) (N + t • H) (M + t • K))
      (-hilbertVolume M / 2 * (C * Matrix.trace (M⁻¹ * K))) 0 := by
  have hd := hilbert_bivolume_hasDerivAt N M H K hN hM (fun q => C * q) C
    (by simpa using (hasDerivAt_id (hilbertVolume M / hilbertVolume N)).const_mul C)
  convert hd using 1
  ring

/-- A concrete one-dimensional discriminant: varying M at N=M=1 gives -C/2.
This tests omission, not Lorentz signature or a solution of field equations. -/
theorem hilbert_bivolume_linear_witness (C : ℝ) (hC : C ≠ 0) :
    deriv (fun t : ℝ => hilbertBiDensity (fun q => C * q)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 + t • 1)) 0 = -C / 2 ∧
    (-C / 2 : ℝ) ≠ 0 := by
  have hd := hilbert_bivolume_linear_hasDerivAt
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 (by simp) (by simp) C
  constructor
  · have he := hd.deriv
    simp only [smul_zero, add_zero] at he
    convert he using 1
    simp [hilbertVolume, Matrix.trace, Matrix.diag]
    ring
  · exact div_ne_zero (neg_ne_zero.mpr hC) (by norm_num)

end JanusAudit
