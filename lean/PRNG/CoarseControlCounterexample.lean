import PRNG.ConditionalAveraging
import PRNG.LagBlindSpot

/-! A finite obstruction to turning marginal conditional-averaging gains into
chain-average gains. The actual kernel has strictly positive entries and an
invariant uniform law. This is a mathematical witness, not a deployed PRNG. -/
open scoped BigOperators
namespace PRNG.CoarseControlCounterexample
open FiniteLaw CertifiedControl PredictableControl

def flip (s : Fin 4) : Fin 4 := ⟨3-s.val, by omega⟩
def bucket (s : Fin 4) : ℕ := if s.val = 3 then 1 else 0
noncomputable def observable (s : Fin 4) : ℝ := if s.val = 0 then 2 else if s.val = 3 then -2 else 0
noncomputable def projected (s : Fin 4) : ℝ := if s.val = 3 then -2 else 2/3

noncomputable def kernel (s : Fin 4) : Law (Fin 4) where
  mass t := 1/40 + if t.val = 3-s.val then 9/10 else 0
  nonneg t := by dsimp; split_ifs <;> norm_num
  total := by fin_cases s <;> norm_num [Fin.sum_univ_succ]

theorem flip_involution (s : Fin 4) : flip (flip s) = s := by
  fin_cases s <;> rfl

theorem transition_positive (s t : Fin 4) : 0 < (kernel s).mass t := by
  unfold kernel
  dsimp
  split_ifs <;> norm_num

theorem uniform_invariant : FiniteLaw.bind LagBlindSpot.seedLaw kernel = LagBlindSpot.seedLaw := by
  apply LagBlindSpot.law_ext
  funext t
  fin_cases t <;> norm_num [FiniteLaw.bind,kernel,flip,LagBlindSpot.seedLaw,Fin.sum_univ_succ]

theorem detailed_balance (s t : Fin 4) :
    LagBlindSpot.seedLaw.mass s*(kernel s).mass t =
      LagBlindSpot.seedLaw.mass t*(kernel t).mass s := by
  fin_cases s <;> fin_cases t <;> norm_num [LagBlindSpot.seedLaw,kernel,flip]

/-- This is the exact conditional mean given the bucket under the uniform law. -/
theorem projected_is_cell_mean (s : Fin 4) :
    projected s = (∑ t : Fin 4, if bucket t = bucket s then observable t else 0)/
      (∑ t : Fin 4, if bucket t = bucket s then (1:ℝ) else 0) := by
  fin_cases s <;> norm_num [projected,observable,bucket,Fin.sum_univ_succ]
  norm_num [show (Finset.univ.filter (fun x : Fin 4 => x.val = 3)).card = 1 by decide]

theorem marginal_means_zero :
    expectation LagBlindSpot.seedLaw observable = 0 ∧
      expectation LagBlindSpot.seedLaw projected = 0 := by
  norm_num [expectation,LagBlindSpot.seedLaw,observable,projected,Fin.sum_univ_succ]

theorem marginal_mse_reduction :
    mse LagBlindSpot.seedLaw observable 0 = 2 ∧
      mse LagBlindSpot.seedLaw projected 0 = 4/3 := by
  norm_num [mse,expectation,LagBlindSpot.seedLaw,observable,projected,Fin.sum_univ_succ]
  norm_num [show (Finset.univ.filter (fun x : Fin 3 => x.val+1 = 3)).card = 1 by decide]

noncomputable def pairAverage (f : Fin 4 → ℝ) (s : Fin 4 × Fin 4) : ℝ :=
  (f s.1+f s.2)/2

theorem pair_means_zero :
    expectation (joint LagBlindSpot.seedLaw kernel) (pairAverage observable) = 0 ∧
      expectation (joint LagBlindSpot.seedLaw kernel) (pairAverage projected) = 0 := by
  norm_num [expectation,joint,LagBlindSpot.seedLaw,kernel,flip,pairAverage,
    observable,projected,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem pair_mse_increase :
    mse (joint LagBlindSpot.seedLaw kernel) (pairAverage observable) 0 = 1/10 ∧
      mse (joint LagBlindSpot.seedLaw kernel) (pairAverage projected) 0 = 7/15 := by
  norm_num [mse,expectation,joint,LagBlindSpot.seedLaw,kernel,flip,pairAverage,
    observable,projected,Fintype.sum_prod_type,Fin.sum_univ_succ]

end PRNG.CoarseControlCounterexample
