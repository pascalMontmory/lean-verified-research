import PRNG.PredictableControl
import PRNG.BenchmarkSpan

/-! Exact finite witnesses. These examples establish neither a speedup nor a
variance ratio for an actual deployed PRNG or Monte Carlo workload. -/
namespace PRNG.ControlExamples
open FiniteLaw CertifiedControl

noncomputable def target (s : Fin 4) : ℝ :=
  3*BenchmarkSpan.first s+BenchmarkSpan.second s

theorem target_mean : expectation LagBlindSpot.seedLaw target = 0 := by
  norm_num [target,expectation,LagBlindSpot.seedLaw,BenchmarkSpan.first,BenchmarkSpan.second,
    LagBlindSpot.output,LagBlindSpot.bit,Fin.sum_univ_succ]

theorem target_variance : variance LagBlindSpot.seedLaw target = 10 := by
  unfold variance
  rw [target_mean]
  norm_num [target,expectation,LagBlindSpot.seedLaw,BenchmarkSpan.first,BenchmarkSpan.second,
    LagBlindSpot.output,LagBlindSpot.bit,Fin.sum_univ_succ]

theorem corrected_identity : corrected target BenchmarkSpan.first 3 = BenchmarkSpan.second := by
  funext s
  simp [corrected,target]

theorem exact_reduction_same_law :
    expectation LagBlindSpot.seedLaw (corrected target BenchmarkSpan.first 3) = 0 ∧
    variance LagBlindSpot.seedLaw (corrected target BenchmarkSpan.first 3) = 1 := by
  rw [corrected_identity]
  constructor
  · exact BenchmarkSpan.all_errors_unbiased.2.1
  · unfold variance
    rw [BenchmarkSpan.all_errors_unbiased.2.1]
    norm_num [expectation,LagBlindSpot.seedLaw,BenchmarkSpan.second,
      LagBlindSpot.output,LagBlindSpot.bit,Fin.sum_univ_succ]

theorem conservative_certificate :
    variance LagBlindSpot.seedLaw (corrected target BenchmarkSpan.first 1) ≤ 8 := by
  have h := robust_variance_gain LagBlindSpot.seedLaw target BenchmarkSpan.first 2 2
    BenchmarkSpan.all_errors_unbiased.1 (by norm_num) (by norm_num)
    (by norm_num [target,expectation,LagBlindSpot.seedLaw,BenchmarkSpan.first,BenchmarkSpan.second,
      LagBlindSpot.output,LagBlindSpot.bit,Fin.sum_univ_succ])
    (by norm_num [expectation,LagBlindSpot.seedLaw,BenchmarkSpan.first,
      LagBlindSpot.output,LagBlindSpot.bit,Fin.sum_univ_succ])
  norm_num [target_variance] at h
  exact h

/-- Choosing the coefficient after seeing the value destroys unbiasedness,
even though the reported variance becomes zero and the raw seed law is unchanged. -/
noncomputable def overfit (s : Fin 4) : ℝ :=
  BenchmarkSpan.first s-(BenchmarkSpan.first s+1)*BenchmarkSpan.first s

theorem overfit_constant (s : Fin 4) : overfit s = -1 := by
  fin_cases s <;> norm_num [overfit,BenchmarkSpan.first,LagBlindSpot.output,LagBlindSpot.bit]

theorem overfit_bias_and_zero_variance :
    expectation LagBlindSpot.seedLaw BenchmarkSpan.first = 0 ∧
    expectation LagBlindSpot.seedLaw overfit = -1 ∧
    variance LagBlindSpot.seedLaw BenchmarkSpan.first = 1 ∧
    variance LagBlindSpot.seedLaw overfit = 0 := by
  have he : expectation LagBlindSpot.seedLaw overfit = -1 := by
    simp only [show overfit = (fun _ => -1) by funext s; exact overfit_constant s]
    exact expectation_const _ _
  refine ⟨BenchmarkSpan.all_errors_unbiased.1,he,?_,?_⟩
  · unfold variance
    rw [BenchmarkSpan.all_errors_unbiased.1]
    norm_num [expectation,LagBlindSpot.seedLaw,BenchmarkSpan.first,
      LagBlindSpot.output,LagBlindSpot.bit,Fin.sum_univ_succ]
  · unfold variance
    simp only [he,overfit_constant,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact expectation_const _ _

end PRNG.ControlExamples
