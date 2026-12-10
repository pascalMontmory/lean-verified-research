import JanusAudit.HilbertVolume

/-!
Audit construction, NOT matter attributed to EPJC 84:1226 (2024).
Source target: src-2024-epjc, eq-2024-action, PDF/printed 14--16,
(80)--(81), (86), (90)--(91). N=g^{-1}, M=gbar^{-1}.
The scalar field value is phi; e0 is a fixed coordinate covector.
L_c = phi^2 + c phi (M(e0,e0)-1), D_c = mu(N) L_c.
No spacetime integration, covariance or field equation is claimed.
-/
namespace JanusAudit

noncomputable def matterCrossL (c : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (phi : ℝ) : ℝ := phi ^ 2 + c * phi * (M 0 0 - 1)

noncomputable def matterCrossDensity (c : ℝ)
    (N M : Matrix (Fin 4) (Fin 4) ℝ) (phi : ℝ) : ℝ :=
  hilbertVolume N * matterCrossL c M phi

/-- Actual scalar-and-metric differential, computed from the polynomial. -/
theorem matter_cross_material_hasDerivAt (c phi psi : ℝ)
    (M K : Matrix (Fin 4) (Fin 4) ℝ) :
    HasDerivAt (fun t : ℝ => matterCrossL c (M + t • K) (phi + t * psi))
      (2 * phi * psi + c * (psi * (M 0 0 - 1) + phi * K 0 0)) 0 := by
  have hp := ((hasDerivAt_id (0 : ℝ)).mul_const psi).const_add phi
  have hm := (((hasDerivAt_id (0 : ℝ)).mul_const (K 0 0)).const_add
    (M 0 0)).sub_const 1
  convert (hp.pow 2).add ((hp.const_mul c).mul hm) using 1
  simp [matterCrossL, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Genuine simultaneous derivative. No derivative of L or D is assumed. -/
theorem matter_cross_density_hasDerivAt (c phi psi : ℝ)
    (N M H K : Matrix (Fin 4) (Fin 4) ℝ) (hN : N.det ≠ 0) :
    HasDerivAt
      (fun t : ℝ => matterCrossDensity c (N + t • H) (M + t • K) (phi + t * psi))
      ((-hilbertVolume N * Matrix.trace (N⁻¹ * H) / 2) * matterCrossL c M phi +
        hilbertVolume N *
          (2 * phi * psi + c * (psi * (M 0 0 - 1) + phi * K 0 0))) 0 := by
  convert (hilbert_volume_hasDerivAt N H hN).mul
    (matter_cross_material_hasDerivAt c phi psi M K) using 1
  simp [matterCrossDensity]

/-- Flat inverse Lorentz metric, signature +---. -/
def matterCrossEta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

/-- Trace-free direction at eta; the second volume has zero first variation. -/
def matterCrossK : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 0, 0]

/-- Explicit diagonal form along the witness path. -/
theorem matter_cross_path_diagonal (t : ℝ) :
    matterCrossEta + t • matterCrossK = Matrix.diagonal ![1+t, -1+t, -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matterCrossEta, matterCrossK, Matrix.diagonal, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]

/-- Nondegenerate Lorentz path on the stated interval, including all signs.
The diagonal normal form above supplies the signature, not determinant alone. -/
theorem matter_cross_lorentz_path (t : ℝ) (ht : -1 < t ∧ t < 1) :
    (matterCrossEta + t • matterCrossK).transpose = matterCrossEta + t • matterCrossK ∧
    (matterCrossEta + t • matterCrossK).det = t^2 - 1 ∧
    (matterCrossEta + t • matterCrossK).det ≠ 0 ∧
    0 < 1+t ∧ -1+t < 0 ∧ (-1 : ℝ) < 0 := by
  rw [matter_cross_path_diagonal]
  have hd : (Matrix.diagonal ![1+t, -1+t, -1, -1] :
      Matrix (Fin 4) (Fin 4) ℝ).det = t^2-1 := by
    simp [Matrix.det_diagonal, Fin.prod_univ_succ]
    ring
  refine ⟨?_, hd, ?_, by linarith, by linarith, by norm_num⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, Matrix.diagonal]
  · rw [hd]
    have h : (1+t)*(-1+t) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    nlinarith

/-- The base volumes really are nonzero and equal to one. -/
theorem matter_cross_eta_volume : matterCrossEta.det = -1 ∧ hilbertVolume matterCrossEta = 1 := by
  have hd : matterCrossEta.det = -1 := by
    norm_num [matterCrossEta, Matrix.det_diagonal, Fin.prod_univ_succ]
  exact ⟨hd, by rw [hilbert_volume_eq, hd]; norm_num⟩

/-- Every first-metric variation agrees, in fact the entire restricted functions
agree for every N and every scalar phi; no derivative existence is assumed. -/
theorem matter_cross_same_first_data (c d phi : ℝ)
    (N H : Matrix (Fin 4) (Fin 4) ℝ) :
    matterCrossDensity c N matterCrossEta phi = matterCrossDensity d N matterCrossEta phi ∧
    (fun t : ℝ => matterCrossDensity c (N + t • H) matterCrossEta phi) =
      (fun t : ℝ => matterCrossDensity d (N + t • H) matterCrossEta phi) := by
  simp [matterCrossDensity, matterCrossL, matterCrossEta, Matrix.diagonal]

/-- The shared first-metric derivatives exist, with their actual value. -/
theorem matter_cross_first_hasDerivAt (c phi : ℝ)
    (N H : Matrix (Fin 4) (Fin 4) ℝ) (hN : N.det ≠ 0) :
    HasDerivAt (fun t : ℝ => matterCrossDensity c (N + t • H) matterCrossEta phi)
      ((-hilbertVolume N * Matrix.trace (N⁻¹ * H) / 2) * phi^2) 0 := by
  have hd := matter_cross_density_hasDerivAt c phi 0 N matterCrossEta H 0 hN
  simpa [matterCrossL, matterCrossEta, Matrix.diagonal] using hd

/-- At the same nondegenerate Lorentz metrics and phi=1 the cross derivative is c. -/
theorem matter_cross_second_hasDerivAt (c : ℝ) :
    HasDerivAt (fun t : ℝ => matterCrossDensity c matterCrossEta
      (matterCrossEta + t • matterCrossK) 1) c 0 := by
  have hd := matter_cross_density_hasDerivAt c 1 0 matterCrossEta matterCrossEta
    0 matterCrossK (by rw [matter_cross_eta_volume.1]; norm_num)
  simp only [zero_smul, add_zero, mul_zero, matter_cross_eta_volume.2,
    Matrix.mul_zero, Matrix.trace_zero, zero_mul, div_zero, zero_div,
    mul_one, one_mul] at hd
  simpa [matterCrossK, Matrix.diagonal] using hd

/-- Nonlinear audit path with exactly constant volume on t > -1.
It passes through eta at zero. The excluded endpoint is not a metric. -/
noncomputable def matterCrossIsoVolumePath (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 + t, -(1 + t)⁻¹, -1, -1]

/-- Exact Lorentz domain and volume, not merely a vanishing first variation.
The displayed diagonal definition and the three signs certify signature +---. -/
theorem matter_cross_isovolume_path (t : ℝ) (ht : -1 < t) :
    (matterCrossIsoVolumePath t).transpose = matterCrossIsoVolumePath t ∧
    (matterCrossIsoVolumePath t).det = -1 ∧
    hilbertVolume (matterCrossIsoVolumePath t) = 1 ∧
    0 < 1 + t ∧ -(1 + t)⁻¹ < 0 ∧ (-1 : ℝ) < 0 := by
  have hp : 0 < 1 + t := by linarith
  have hn : 1 + t ≠ 0 := ne_of_gt hp
  have hd : (matterCrossIsoVolumePath t).det = -1 := by
    simp [matterCrossIsoVolumePath, Matrix.det_diagonal, Fin.prod_univ_succ, hn]
  refine ⟨?_, hd, ?_, hp, neg_neg_of_pos (inv_pos.mpr hp), by norm_num⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matterCrossIsoVolumePath, Matrix.transpose_apply, Matrix.diagonal]
  · rw [hilbert_volume_eq, hd]
    norm_num

/-- The constant-volume path meets the original witness, so every first-metric
datum already established there applies without a new matter assumption. -/
theorem matter_cross_isovolume_base : matterCrossIsoVolumePath 0 = matterCrossEta := by
  norm_num [matterCrossIsoVolumePath, matterCrossEta]

/-- Real cross variation on the volume-preserving Lorentz path: the density is
exactly 1+c*t. The equality is algebraic on R; metric use requires t > -1. -/
theorem matter_cross_isovolume_density (c : ℝ) :
    (∀ t : ℝ, matterCrossDensity c matterCrossEta (matterCrossIsoVolumePath t) 1 =
      1 + c * t) ∧
    HasDerivAt (fun t : ℝ =>
      matterCrossDensity c matterCrossEta (matterCrossIsoVolumePath t) 1) c 0 := by
  have he (t : ℝ) :
      matterCrossDensity c matterCrossEta (matterCrossIsoVolumePath t) 1 = 1 + c * t := by
    simp [matterCrossDensity, matter_cross_eta_volume.2, matterCrossL,
      matterCrossIsoVolumePath, Matrix.diagonal]
  refine ⟨he, ?_⟩
  simp_rw [he]
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1


/-- Exact information obstruction: identical values, all first-metric derivatives,
and the very same two volume functions, but cross derivatives 0 and 1.
All derivatives below are genuine by the preceding differential theorem. -/
theorem matter_cross_underdetermined :
    matterCrossDensity 0 matterCrossEta matterCrossEta 1 =
      matterCrossDensity 1 matterCrossEta matterCrossEta 1 ∧
    (∀ H : Matrix (Fin 4) (Fin 4) ℝ,
      deriv (fun t : ℝ => matterCrossDensity 0 (matterCrossEta + t • H) matterCrossEta 1) 0 =
      deriv (fun t : ℝ => matterCrossDensity 1 (matterCrossEta + t • H) matterCrossEta 1) 0) ∧
    deriv (fun t : ℝ => matterCrossDensity 0 matterCrossEta
      (matterCrossEta + t • matterCrossK) 1) 0 = 0 ∧
    deriv (fun t : ℝ => matterCrossDensity 1 matterCrossEta
      (matterCrossEta + t • matterCrossK) 1) 0 = 1 ∧
    deriv (fun t : ℝ => matterCrossDensity 0 matterCrossEta
      (matterCrossEta + t • matterCrossK) 1) 0 ≠
    deriv (fun t : ℝ => matterCrossDensity 1 matterCrossEta
      (matterCrossEta + t • matterCrossK) 1) 0 := by
  refine ⟨(matter_cross_same_first_data 0 1 1 matterCrossEta 0).1, ?_,
    (matter_cross_second_hasDerivAt 0).deriv, (matter_cross_second_hasDerivAt 1).deriv, ?_⟩
  · intro H
    rw [(matter_cross_same_first_data 0 1 1 matterCrossEta H).2]
  · rw [(matter_cross_second_hasDerivAt 0).deriv, (matter_cross_second_hasDerivAt 1).deriv]
    norm_num

/-- No rule of just the density value, its complete first-metric directional
variation, and the two volumes can recover the missing cross variation. -/
theorem matter_cross_no_reconstruction :
    ¬ ∃ F : ℝ → (Matrix (Fin 4) (Fin 4) ℝ → ℝ) → ℝ → ℝ → ℝ,
      ∀ c : ℝ,
        F (matterCrossDensity c matterCrossEta matterCrossEta 1)
          (fun H => deriv (fun t : ℝ =>
            matterCrossDensity c (matterCrossEta + t • H) matterCrossEta 1) 0)
          (hilbertVolume matterCrossEta) (hilbertVolume matterCrossEta) =
        deriv (fun t : ℝ => matterCrossDensity c matterCrossEta
          (matterCrossEta + t • matterCrossK) 1) 0 := by
  rintro ⟨F, hF⟩
  have h0 := hF 0
  have h1 := hF 1
  have hv := matter_cross_underdetermined.1
  have hf := funext matter_cross_underdetermined.2.1
  rw [hv, hf, (matter_cross_second_hasDerivAt 0).deriv] at h0
  rw [(matter_cross_second_hasDerivAt 1).deriv] at h1
  linarith

end JanusAudit
