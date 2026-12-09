import EnincaMath.EffectiveProfile

/-!
EM-003, supra-threshold witness: S2-S3 of the internal source
docs/programs/enincamath/EM-003-superthreshold-attainment-v1.md, version 1,
read at base 4b4ac358e573bb6c505e2b82a304170da2530178.
source_id: em-supra-attainment-v1; locator: S1 (class), S2-S3 (witness).
The source horizon of G5 is H=delta/eta, not the observation horizon h.
G5 and A1-A3 are reused. No universal upper bound or physical claim.
-/

namespace EnincaMath

/-- S1: all seven clauses, with the actual defect and an explicit fixed k. -/
structure SuperthresholdAdmissible (M ε η h δ k lam : ℝ) (a E : ℝ → ℝ) : Prop where
  amplitude_regular : ContDiff ℝ 2 a
  energy_regular : Differentiable ℝ E
  velocity_bound : ∀ t ∈ Set.Icc 0 h, |deriv a t| ≤ M
  residual_bound : ∀ t ∈ Set.Icc 0 h, |attainmentR a k t| ≤ ε
  anchored : attainmentF a k 0 - lam * E 0 = 0
  defect_bound : ∀ t : ℝ, |attainmentF a k t - lam * E t| ≤ δ
  defect_derivative_bound : ∀ t ∈ Set.Icc 0 h,
    |deriv (fun x => attainmentF a k x - lam * E x) t| ≤ η

/-- S2a: these are precisely the side conditions needed at G5's horizon H. -/
theorem superthreshold_parameters (η h δ : ℝ)
    (hη : 0 < η) (hh : 0 < h) (hδ : η * h < δ) :
    0 < δ / η - h ∧ δ / η - h < δ / η ∧
    δ / η - (δ / η - h) = h ∧ η * (δ / η) = δ := by
  have hH : h < δ / η := (lt_div_iff hη).mpr (by simpa [mul_comm] using hδ)
  refine ⟨sub_pos.mpr hH, by linarith, by ring, ?_⟩
  field_simp [ne_of_gt hη]

/-- S2c: h is the start of the right rounding, rather than G5's terminal H. -/
theorem superthreshold_profile_endpoints (η h δ : ℝ)
    (hη : 0 < η) (hh : 0 < h) (hδ : η * h < δ) :
    g5Profile η (δ / η) (δ / η - h) 0 = 0 ∧
    g5Profile η (δ / η) (δ / η - h) h = η * h := by
  obtain ⟨hr, hrH, hjoin, _⟩ := superthreshold_parameters η h δ hη hh hδ
  have hj := g5_profile_junctions η (δ / η) (δ / η - h) hr hrH
  exact ⟨hj.2.1.1, by simpa only [hjoin] using hj.2.2.1.1⟩

/-- S3c: global identity for the effective defect, not an independent D. -/
theorem superthreshold_effective_defect (M ε η h δ lam : ℝ) (hlam : lam ≠ 0) :
    (fun t => attainmentF (g5Affine M) (ε - M ^ 2) t -
      lam * g5Energy M ε η (δ / η) (δ / η - h) lam t) =
    fun t => -g5Profile η (δ / η) (δ / η - h) t := by
  exact g5_effective_defect_eq M ε η (δ / η) (δ / η - h) lam hlam

/-- S2-S3: every admissibility clause is proved before terminal equality. -/
theorem superthreshold_witness_admissible (M ε η h δ lam : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η) (hh : 0 < h)
    (hδ : η * h < δ) (hlam : lam ≠ 0) :
    SuperthresholdAdmissible M ε η h δ (ε - M ^ 2) lam
      (g5Affine M) (g5Energy M ε η (δ / η) (δ / η - h) lam) := by
  obtain ⟨hr, hrH, _, hscale⟩ := superthreshold_parameters η h δ hη hh hδ
  obtain ⟨h0, hamp, hD⟩ :=
    g5_effective_defect_bounds M ε η (δ / η) (δ / η - h) lam hlam hη hr hrH
  refine ⟨g5_affine_contDiff M,
    fun t => (g5_energy_hasDerivAt M ε η (δ / η) (δ / η - h) lam hr hrH t).differentiableAt,
    ?_, ?_, h0, ?_, ?_⟩
  · intro t _
    rw [g5_affine_deriv, abs_of_nonneg hM]
  · intro t _
    rw [(g5_affine_FR M ε t).2, abs_of_nonneg hε]
  · intro t
    simpa only [hscale] using hamp t
  · intro t _
    exact hD t

/-- S3e, signed increment. No division by M or epsilon. -/
theorem superthreshold_terminal_increment (M ε η h δ lam : ℝ)
    (hη : 0 < η) (hh : 0 < h) (hδ : η * h < δ) :
    g5Energy M ε η (δ / η) (δ / η - h) lam h -
      g5Energy M ε η (δ / η) (δ / η - h) lam 0 =
    ((3 * M * ε + η) * h) / lam := by
  obtain ⟨h0, hterminal⟩ := superthreshold_profile_endpoints η h δ hη hh hδ
  simp only [g5Energy, h0, hterminal, g5Affine]
  ring

/-- S3e for either sign of nonzero lambda; M=0 and epsilon=0 are included. -/
theorem superthreshold_terminal_abs (M ε η h δ lam : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η) (hh : 0 < h)
    (hδ : η * h < δ) :
    |g5Energy M ε η (δ / η) (δ / η - h) lam h -
      g5Energy M ε η (δ / η) (δ / η - h) lam 0| =
    ((3 * M * ε + η) * h) / |lam| := by
  rw [superthreshold_terminal_increment M ε η h δ lam hη hh hδ, abs_div]
  have hnum : 0 ≤ (3 * M * ε + η) * h :=
    mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hε) hη.le) hh.le
  rw [abs_of_nonneg hnum]

/-- S3: an explicit admissible C1 energy attains the stated value at chosen k.
This is existence plus equality, not a proof of the universal upper bound S1a. -/
theorem superthreshold_attainment (M ε η h δ lam : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 < η) (hh : 0 < h)
    (hδ : η * h < δ) (hlam : lam ≠ 0) :
    ∃ a E : ℝ → ℝ, SuperthresholdAdmissible M ε η h δ (ε - M ^ 2) lam a E ∧
      ContDiff ℝ 1 E ∧ |E h - E 0| = ((3 * M * ε + η) * h) / |lam| := by
  obtain ⟨hr, hrH, _, _⟩ := superthreshold_parameters η h δ hη hh hδ
  exact ⟨g5Affine M, g5Energy M ε η (δ / η) (δ / η - h) lam,
    superthreshold_witness_admissible M ε η h δ lam hM hε hη hh hδ hlam,
    g5_energy_contDiff M ε η (δ / η) (δ / η - h) lam hr hrH,
    superthreshold_terminal_abs M ε η h δ lam hM hε hη hh hδ⟩

end EnincaMath
