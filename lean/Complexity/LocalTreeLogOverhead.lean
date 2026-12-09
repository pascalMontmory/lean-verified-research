import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Asymptotic estimates used in auditing a parameter extension of the
sumset-extractor lower bound for non-oblivious local decision trees.

This file formalizes only the analytic limits. The separator and
sumset-extractor argument remain the cited paper's proof, not a Lean theorem
in this project.
-/

open Filter
open scoped Topology

namespace LocalTreeLogOverhead

theorem log_div_rpow_tendsto_zero {c : ℝ} (hc : c < 1) :
    Tendsto (fun r : ℝ => Real.log r / r ^ (1 - c)) atTop (nhds 0) := by
  have hpow : 0 < 1 - c := by linarith
  exact (isLittleO_log_rpow_atTop hpow).tendsto_div_nhds_zero

theorem rpow_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => r ^ c) atTop atTop :=
  tendsto_rpow_atTop hc

#print axioms log_div_rpow_tendsto_zero
#print axioms rpow_tendsto_atTop

end LocalTreeLogOverhead
