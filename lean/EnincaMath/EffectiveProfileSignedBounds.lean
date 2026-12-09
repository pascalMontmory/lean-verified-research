import EnincaMath.EffectiveProfile

/-!
EM-003/A1-A3 consolidation: signed bounds for the actual defect F-lambda*E.
Internal source: EM-003-global-amplitude-threshold-v1.md, G5, lines 142-167,
at base e4966913441955c068d5be67f59eb9c50d7f0aeb.
Applicability: EM-003-A1A3-support-consolidation-v1.md, S1.
No new piecewise proof, terminal equality, supremum or physical claim.
-/

namespace EnincaMath

/-- Negation transports Ba/Bp to the actual defect, on the whole real line. -/
theorem g5_effective_defect_signed_bounds (M ε η h r lam : ℝ)
    (hlam : lam ≠ 0) (hη : 0 < η) (hr : 0 < r) (hrh : r < h) (t : ℝ) :
    (-η * h + η * r / 2 ≤ g5EffectiveDefect M ε η h r lam t ∧
      g5EffectiveDefect M ε η h r lam t ≤ η * r / 2) ∧
    (-η ≤ deriv (g5EffectiveDefect M ε η h r lam) t ∧
      deriv (g5EffectiveDefect M ε η h r lam) t ≤ 0) := by
  obtain ⟨hlo, hhi⟩ := g5_profile_bounds η h r hη hr hrh t
  have hs := g5_profile_deriv_bounds η h r hη hr hrh t
  rw [g5_profile_deriv η h r hr hrh] at hs
  constructor
  · rw [g5_effective_defect_eq M ε η h r lam hlam]
    constructor <;> linarith
  · rw [(g5_effective_defect_hasDerivAt M ε η h r lam hlam hr hrh t).deriv]
    constructor <;> linarith [hs.1, hs.2]

end EnincaMath
