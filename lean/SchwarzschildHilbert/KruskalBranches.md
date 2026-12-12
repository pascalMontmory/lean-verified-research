# SchwarzschildHilbert/KruskalBranches — source et preuves en Markdown

[Source Lean](KruskalBranches.lean) · [Formules et portée](../../docs/schwarzschild-hilbert.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `1906f65a9cc8fbdef3d745adaf5ab3e879e0769c6db372f6c4e035e742467785`.
- Déclarations de ce fichier dans le catalogue : **15**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `SchwarzschildHilbert.kruskal_log_argument_ne_zero`
- `SchwarzschildHilbert.kruskalKMinus_pos`
- `SchwarzschildHilbert.kruskalKPlus_pos`
- `SchwarzschildHilbert.kruskal_nonzero`
- `SchwarzschildHilbert.kruskal_exp_xi`
- `SchwarzschildHilbert.kruskalFMinus_exterior`
- `SchwarzschildHilbert.kruskalFMinus_interior`
- `SchwarzschildHilbert.kruskalFMinus_interior_neg`
- `SchwarzschildHilbert.kruskalFPlus_interior_neg`
- `SchwarzschildHilbert.kruskalFMinus_at_mass`
- `SchwarzschildHilbert.petit92_interior_counterexample`
- `SchwarzschildHilbert.petit85_exterior_normalization`
- `SchwarzschildHilbert.petit85_exterior_amplitude`
- `SchwarzschildHilbert.petit85_exterior_coordinate`
- `SchwarzschildHilbert.kruskalKMinus_lt_plus`

## Portée enregistrée

m\>0, r≠2m. The argument r/(2m)-1 of the absolute logarithm is nonzero. Scalar mathematics only; no global or empirical validation.

m\>0,r\>0. Primary negative-exponent factor kMinus is strictly positive. Scalar mathematics only; no global or empirical validation.

m\>0,r\>0. Printed positive-exponent factor kPlus is strictly positive. Scalar mathematics only; no global or empirical validation.

m\>0,r\>0,r≠2m. m,r,2m,16m², absolute logarithm argument and both k factors are nonzero. Scalar mathematics only; no global or empirical validation.

m\>0,r≠2m. exp(xi/(2m))=exp(r/(2m))\*abs(r/(2m)-1). Auxiliary real identity; r may be negative here. Scalar mathematics only; no global or empirical validation.

m\>0,r\>2m. FMinus=exp(xi/(2m))/(16m²); equality derived from definitions, not assumed. Scalar mathematics only; no global or empirical validation.

m\>0,0\<r\<2m. FMinus=-exp(xi/(2m))/(16m²); exact real branch correction, not the printed positive equality. Scalar mathematics only; no global or empirical validation.

m\>0,0\<r\<2m. FMinus is strictly negative. Scalar mathematics only; no global or empirical validation.

m\>0,0\<r\<2m. FPlus is strictly negative even with the printed positive exponent. Scalar mathematics only; no global or empirical validation.

m\>0,r=m. Exact value FMinus(m,m)=-exp(1/2)/(32m²). Scalar mathematics only; no global or empirical validation.

m\>0,r=m. FMinus differs from the positive right hand side of (92); no complex coordinates or metric assertion. Scalar mathematics only; no global or empirical validation.

m\>0,r\>2m. The f² line of (85), eta=1/(4m), normalizes to kMinus, preserving the negative exponent. Scalar mathematics only; no global or empirical validation.

m\>0,r\>2m. Common u,v amplitude of (85), eta=1/(4m), equals sqrt(r/(2m)-1)\*exp(r/(4m)). Scalar mathematics only; no global or empirical validation.

m\>0,r\>2m, x real, h arbitrary real function. Common amplitude times h(eta\*x) normalizes to sqrt(r/(2m)-1)\*exp(r/(4m))\*h(x/(4m)). Instantiate h=cosh or sinh for u,v; no differential conclusion. Scalar mathematics only; no global or empirical validation.

m\>0,r\>0. kMinus\<kPlus: exact separation of exponent variants; independent of the interior branch sign. Scalar mathematics only; no global or empirical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Real scalar branch identities, not a metric extension.
Sources: sh-src-petit-hilbert-2021, PDF pp.53--56 (82)--(96), and
sh-src-kruskal-1960, printed p.1744 Table II. The latter uses geometric
mass m*; here m=m*. Petit (86)/(88)'s positive exponent is kept separately.
See corpus/schwarzschild-hilbert/hil21-kruskal/COLLATION.md.
-/
namespace SchwarzschildHilbert

noncomputable def kruskalXi (m r : ℝ) : ℝ :=
  r + 2 * m * Real.log |r / (2 * m) - 1|

noncomputable def kruskalKMinus (m r : ℝ) : ℝ :=
  (32 * m ^ 3 / r) * Real.exp (-(r / (2 * m)))

noncomputable def kruskalKPlus (m r : ℝ) : ℝ :=
  (32 * m ^ 3 / r) * Real.exp (r / (2 * m))

noncomputable def kruskalFMinus (m r : ℝ) : ℝ :=
  (1 - 2 * m / r) / kruskalKMinus m r

noncomputable def kruskalFPlus (m r : ℝ) : ℝ :=
  (1 - 2 * m / r) / kruskalKPlus m r

noncomputable def petitFactor85 (m r η : ℝ) : ℝ :=
  (2 * m / (η ^ 2 * r)) * (r / (2 * m) - 1) ^ (1 - 4 * m * η) *
    Real.exp (-2 * η * r)

/-- The real logarithm is used only away from its zero argument. -/
theorem kruskal_log_argument_ne_zero {m r : ℝ} (hm : 0 < m) (hr : r ≠ 2*m) :
    r / (2*m) - 1 ≠ 0 := by
  intro h
  have hdiv : r / (2*m) = 1 := by linarith
  have := (div_eq_iff (show 2*m ≠ 0 by positivity)).mp hdiv
  apply hr
  linarith

theorem kruskalKMinus_pos {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    0 < kruskalKMinus m r := by
  unfold kruskalKMinus
  positivity

theorem kruskalKPlus_pos {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    0 < kruskalKPlus m r := by
  unfold kruskalKPlus
  positivity

/-- All denominators and the logarithm argument in the contract are nonzero. -/
theorem kruskal_nonzero {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (hne : r ≠ 2*m) :
    m ≠ 0 ∧ r ≠ 0 ∧ 2*m ≠ 0 ∧ 16*m^2 ≠ 0 ∧
      |r/(2*m)-1| ≠ 0 ∧ kruskalKMinus m r ≠ 0 ∧ kruskalKPlus m r ≠ 0 := by
  exact ⟨ne_of_gt hm, ne_of_gt hr, by positivity, by positivity,
    abs_ne_zero.mpr (kruskal_log_argument_ne_zero hm hne),
    ne_of_gt (kruskalKMinus_pos hm hr), ne_of_gt (kruskalKPlus_pos hm hr)⟩

theorem kruskal_exp_xi {m r : ℝ} (hm : 0 < m) (hne : r ≠ 2*m) :
    Real.exp (kruskalXi m r / (2*m)) =
      Real.exp (r/(2*m)) * |r/(2*m)-1| := by
  have hx : 0 < |r/(2*m)-1| := abs_pos.mpr (kruskal_log_argument_ne_zero hm hne)
  have he : kruskalXi m r / (2*m) = r/(2*m) + Real.log |r/(2*m)-1| := by
    unfold kruskalXi
    field_simp [ne_of_gt hm]
    ring
  rw [he, Real.exp_add, Real.exp_log hx]

/-- Exterior identity; no equality for F is assumed. -/
theorem kruskalFMinus_exterior {m r : ℝ} (hm : 0 < m) (hr : 2*m < r) :
    kruskalFMinus m r = Real.exp (kruskalXi m r / (2*m)) / (16*m^2) := by
  have hr0 : 0 < r := by linarith
  have hq : 0 < r/(2*m)-1 := by
    have hd : (1:ℝ) < r/(2*m) :=
      (lt_div_iff (show 0 < 2*m by positivity)).mpr (by simpa using hr)
    linarith
  rw [kruskal_exp_xi hm (ne_of_gt hr), abs_of_pos hq]
  unfold kruskalFMinus kruskalKMinus
  rw [Real.exp_neg]
  field_simp [ne_of_gt hm, ne_of_gt hr0, Real.exp_ne_zero]
  ring

/-- Interior identity has the opposite sign, while xi remains real. -/
theorem kruskalFMinus_interior {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hr2 : r < 2*m) :
    kruskalFMinus m r = -Real.exp (kruskalXi m r / (2*m)) / (16*m^2) := by
  have hq : r/(2*m)-1 < 0 := by
    have hd : r/(2*m) < (1:ℝ) :=
      (div_lt_iff (show 0 < 2*m by positivity)).mpr (by simpa using hr2)
    linarith
  rw [kruskal_exp_xi hm (ne_of_lt hr2), abs_of_neg hq]
  unfold kruskalFMinus kruskalKMinus
  rw [Real.exp_neg]
  field_simp [ne_of_gt hm, ne_of_gt hr, Real.exp_ne_zero]
  ring

theorem kruskalFMinus_interior_neg {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hr2 : r < 2*m) : kruskalFMinus m r < 0 := by
  rw [kruskalFMinus_interior hm hr hr2]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (by positivity)

/-- Printed positive exponent does not remove the interior sign obstruction. -/
theorem kruskalFPlus_interior_neg {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hr2 : r < 2*m) : kruskalFPlus m r < 0 := by
  have hn : 1 - 2*m/r < 0 := by
    have hd : (1:ℝ) < 2*m/r := (lt_div_iff hr).mpr (by simpa using hr2)
    linarith
  exact div_neg_of_neg_of_pos hn (kruskalKPlus_pos hm hr)

/-- Exact parametric witness at r=m. -/
theorem kruskalFMinus_at_mass {m : ℝ} (hm : 0 < m) :
    kruskalFMinus m m = -Real.exp (1/2) / (32*m^2) := by
  have hq : m/(2*m) = (1:ℝ)/2 := by field_simp [ne_of_gt hm]; ring
  unfold kruskalFMinus kruskalKMinus
  rw [hq, Real.exp_neg]
  field_simp [ne_of_gt hm, Real.exp_ne_zero]
  ring

/-- Equation (92), with the positive sign, fails at the exact interior point r=m. -/
theorem petit92_interior_counterexample {m : ℝ} (hm : 0 < m) :
    kruskalFMinus m m ≠ Real.exp (kruskalXi m m / (2*m)) / (16*m^2) := by
  have hn := kruskalFMinus_interior_neg hm hm (show m < 2*m by linarith)
  have hp : 0 < Real.exp (kruskalXi m m / (2*m)) / (16*m^2) := by positivity
  exact ne_of_lt (lt_trans hn hp)

/-- Normalize only the exterior use of (85); no interior rpow interpretation. -/
theorem petit85_exterior_normalization {m r : ℝ} (hm : 0 < m) (hr : 2*m < r) :
    petitFactor85 m r (1/(4*m)) = kruskalKMinus m r := by
  have hr0 : 0 < r := by linarith
  have hz : (1:ℝ) - 4*m*(1/(4*m)) = 0 := by field_simp [ne_of_gt hm]
  have he : (-2:ℝ)*(1/(4*m))*r = -(r/(2*m)) := by field_simp [ne_of_gt hm]; ring
  unfold petitFactor85 kruskalKMinus
  rw [hz, Real.rpow_zero, mul_one, he]
  congr 1
  field_simp [ne_of_gt hm, ne_of_gt hr0]
  ring

/-- Common amplitude of u and v in (85), specialized on its exterior domain. -/
theorem petit85_exterior_amplitude {m r : ℝ} (hm : 0 < m) (_hr : 2*m < r) :
    (r/(2*m)-1) ^ (2*m*(1/(4*m))) * Real.exp ((1/(4*m))*r) =
      Real.sqrt (r/(2*m)-1) * Real.exp (r/(4*m)) := by
  have hp : (2:ℝ)*m*(1/(4*m)) = 1/2 := by field_simp [ne_of_gt hm]; ring
  have he : (1/(4*m))*r = r/(4*m) := by ring
  rw [hp, he, Real.sqrt_eq_rpow]

/-- Instantiating h with cosh and sinh normalizes the u and v lines of (85). -/
theorem petit85_exterior_coordinate {m r : ℝ} (hm : 0 < m) (hr : 2*m < r)
    (x : ℝ) (h : ℝ → ℝ) :
    ((r/(2*m)-1) ^ (2*m*(1/(4*m))) * Real.exp ((1/(4*m))*r)) *
      h ((1/(4*m))*x) =
    (Real.sqrt (r/(2*m)-1) * Real.exp (r/(4*m))) * h (x/(4*m)) := by
  rw [petit85_exterior_amplitude hm hr]
  have he : (1/(4*m))*x = x/(4*m) := by ring
  rw [he]

/-- The printed positive and primary negative exponent factors are distinct. -/
theorem kruskalKMinus_lt_plus {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    kruskalKMinus m r < kruskalKPlus m r := by
  have hq : 0 < r/(2*m) := by positivity
  have he : Real.exp (-(r/(2*m))) < Real.exp (r/(2*m)) :=
    Real.exp_lt_exp.mpr (by linarith)
  exact mul_lt_mul_of_pos_left he (by positivity)

end SchwarzschildHilbert
````
