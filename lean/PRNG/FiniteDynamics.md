# PRNG/FiniteDynamics — source et preuves en Markdown

[Source Lean](FiniteDynamics.lean) · [Formules et portée](../../docs/prng-tacm.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `531e27015c3989895a98f682825c0044a13d8f963cc92a3a5af74022318512a5`.
- Déclarations de ce fichier dans le catalogue : **7**.
- Recompilation et audit du projet terminés : `2026-12-10T12:54:57.365017+00:00`.

## Énoncés indexés

- `PRNG.FiniteDynamics.affine_injective`
- `PRNG.FiniteDynamics.affine_inverse`
- `PRNG.FiniteDynamics.point_expectation`
- `PRNG.FiniteDynamics.point_tv_uniform`
- `PRNG.FiniteDynamics.uniform_permutation_expectation`
- `PRNG.FiniteDynamics.v203_constants`
- `PRNG.FiniteDynamics.v203_multiplier_unit`

## Portée enregistrée

Dirac expectation and exact TV to uniform; expectation invariant under permutation; affine unit inverse/injectivity and V2.03 multiplier-unit certificate. Full LCG period is not proved here.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import PRNG.FiniteSupport
import PRNG.Counter

/-! TACM 2.0 T2/T4: permutation invariance is different from convergence
from a fixed seed. The full Hull--Dobell/output-period theorem is not here. -/
open scoped BigOperators
namespace PRNG.FiniteDynamics
open FiniteLaw FiniteSupport

noncomputable def pointLaw {n : ℕ} (s : Fin n) : Law (Fin n) where
  mass x := if x = s then 1 else 0
  nonneg x := by dsimp; split_ifs <;> norm_num
  total := by simp

theorem point_expectation {n : ℕ} (s : Fin n) (f : Fin n → ℝ) :
    expectation (pointLaw s) f = f s := by simp [expectation, pointLaw]

theorem point_tv_uniform {n : ℕ} (hn : 0 < n) (s : Fin n) :
    tv (pointLaw s) (uniform n hn) = 1-1/(n:ℝ) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hi : (1:ℝ)/n ≤ 1 := (div_le_one hnR).mpr hn1
  have hp : (0:ℝ) ≤ 1/(n:ℝ) := by positivity
  unfold tv
  have he : (∑ x : Fin n, |(pointLaw s).mass x-(uniform n hn).mass x|) =
      (1-1/(n:ℝ))+(n-1)*(1/(n:ℝ)) := by
    calc
      _ = ∑ x : Fin n, if x = s then (1-1/(n:ℝ)) else 1/(n:ℝ) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : x = s
        · simp [pointLaw, uniform, h, abs_of_nonneg (sub_nonneg.mpr hi)]
          simpa only [one_div] using hi
        · simp [pointLaw, uniform, h, abs_of_nonneg hp]
      _ = _ := by
        have hf : (Finset.univ.filter fun x : Fin n => x = s) = {s} := by ext x; simp
        simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem, hf,
          Nat.cast_sub (Nat.succ_le_of_lt hn)]
  rw [he]
  field_simp
  ring

theorem uniform_permutation_expectation {n : ℕ} (hn : 0 < n)
    (e : Fin n ≃ Fin n) (f : Fin n → ℝ) :
    expectation (uniform n hn) (fun x => f (e x)) = expectation (uniform n hn) f := by
  unfold expectation uniform
  exact Fintype.sum_equiv e _ _ (fun x => rfl)

theorem affine_inverse (m : ℕ) (a : (ZMod m)ˣ) (b x : ZMod m) :
    ↑(a⁻¹) * (↑a*x+b-b) = x := by simp [mul_assoc]

theorem affine_injective (m : ℕ) (a : (ZMod m)ˣ) (b : ZMod m) :
    Function.Injective (fun x : ZMod m => ↑a*x+b) := by
  intro x y h
  have h' := congrArg (fun z : ZMod m => ↑(a⁻¹)*(z-b)) h
  simpa only [affine_inverse] using h'

theorem v203_multiplier_unit : IsUnit (6364136223846793005 : ZMod (2^64)) := by
  exact Counter.odd_step_isUnit 64 6364136223846793005 (by decide)

theorem v203_constants : (6364136223846793005:ℕ)%4 = 1 ∧ Odd (1442695040888963407:ℕ) := by
  decide

end PRNG.FiniteDynamics
````
