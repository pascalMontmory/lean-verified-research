import JanusAudit.FLRWRicci22

/-!
# Reception of the effective Ricci22 degenerate witness

Source metric: Petit, Margnat, Zejli, EPJC 84:1226 (2024), publisher PDF,
DOI 10.1140/epjc/s10052-024-13569-w, p.16, (92a).
This value is an audit construction, not a formula printed in the article.

The statement and name are preserved from the mathematician's archived support:
reports/research/20261126-flrw-ricci22-204f99a/reception-20261126T043645/
mathematicien-support.json. The proof now reuses the integrated, unsimplified
bridge `flrw_ricci22_eq_expansion`, whose premises do not require D != 0.

At a=1, k=u=1, theta=pi/2, D=1-k*u^2=0. Lean's totalized coordinate
expression is 3, whereas the regular scalar formula would give 2.
There is no regular metric interpretation at this point. In particular this
is not a counterexample to the published dust branch k=-1 in p.16, (95).
No R33, complete Ricci/Einstein, material closure or physical validation follows.
-/

namespace JanusAudit

/-- Exact evaluation outside the regular chart; reception of an archived result. -/
theorem support_ricci22_effective_degenerate :
    flrwCoordinateRicci (fun _ : ℝ => 1) 1 ![0, 1, Real.pi / 2, 0] 2 2 = 3 := by
  rw [flrw_ricci22_eq_expansion (fun _ : ℝ => 1) 1 ![0, 1, Real.pi / 2, 0] 0 0
    (hasDerivAt_const _ _)
    (by
      convert (hasDerivAt_const (0 : ℝ) (0 : ℝ)) using 1
      funext x
      exact deriv_const x 1)
    (by simp)]
  norm_num [flrwRicci22Expansion]

end JanusAudit
