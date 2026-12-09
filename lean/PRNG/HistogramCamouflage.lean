import PRNG.LagBlindSpot
import PRNG.FiniteSupport
import PRNG.Pearson

/-! A bijective output mixer can make a coarse histogram perfect while leaving
full-state total variation unchanged. Data processing and permutation invariance
are classical; the explicit four-state witness targets histogram optimization. -/
open scoped BigOperators
namespace PRNG.HistogramCamouflage
open FiniteLaw FiniteSupport

noncomputable def relabel {α : Type*} [Fintype α] (μ : Law α) (e : α ≃ α) : Law α where
  mass x := μ.mass (e.symm x)
  nonneg x := μ.nonneg _
  total := by
    calc
      (∑ x, μ.mass (e.symm x)) = ∑ x, μ.mass x := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = 1 := μ.total

theorem tv_invariant {α : Type*} [Fintype α] (μ ν : Law α) (e : α ≃ α) :
    tv (relabel μ e) (relabel ν e) = tv μ ν := by
  unfold tv relabel
  congr 1
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

theorem uniform_invariant {n : ℕ} (hn : 0 < n) (e : Fin n ≃ Fin n) :
    relabel (uniform n hn) e = uniform n hn := by
  apply LagBlindSpot.law_ext
  rfl

theorem distance_uniform_invariant {n : ℕ} (hn : 0 < n) (μ : Law (Fin n)) (e : Fin n ≃ Fin n) :
    tv (relabel μ e) (uniform n hn) = tv μ (uniform n hn) := by
  simpa only [uniform_invariant] using tv_invariant μ (uniform n hn) e

noncomputable def source : Law (Fin 4) where
  mass x := if x.val < 2 then 1/2 else 0
  nonneg x := by dsimp; split_ifs <;> norm_num
  total := by norm_num [Fin.sum_univ_succ]

noncomputable def mixer : Fin 4 ≃ Fin 4 := Equiv.swap 1 2

def coarse (x : Fin 4) : Fin 2 := ⟨x.val/2, by omega⟩

theorem coarse_law_becomes_uniform : map (relabel source mixer) coarse = uniform 2 (by decide) := by
  apply LagBlindSpot.law_ext
  funext b
  fin_cases b <;>
    norm_num [map,FiniteLaw.bind,point,relabel,source,mixer,Equiv.swap_apply_def,coarse,uniform,Fin.sum_univ_succ,Fin.ext_iff,Fin.succ]

theorem full_distance_stays_half : tv source (uniform 4 (by decide)) = 1/2 ∧
    tv (relabel source mixer) (uniform 4 (by decide)) = 1/2 := by
  rw [distance_uniform_invariant]
  norm_num [tv,source,uniform,Fin.sum_univ_succ]
  norm_num [abs_div]

theorem coarse_pearson_before_after :
    Pearson.statistic (map source coarse).mass (uniform 2 (by decide)).mass = 1 ∧
    Pearson.statistic (map (relabel source mixer) coarse).mass (uniform 2 (by decide)).mass = 0 := by
  rw [coarse_law_becomes_uniform]
  norm_num [Pearson.statistic,map,FiniteLaw.bind,point,source,coarse,uniform,Fin.sum_univ_succ]

end PRNG.HistogramCamouflage
