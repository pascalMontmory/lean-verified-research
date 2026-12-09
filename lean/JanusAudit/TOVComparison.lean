import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
Source: Petit, Margnat and Zejli, EPJC 84:1226 (2024), publisher PDF,
page 20, equations (118) and (125); (117) for the reduced exact point.
DOI: 10.1140/epjc/s10052-024-13569-w; source id: src-2024-epjc.
PDF SHA-256: 40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
Page 20 was visually checked again for this integration on 2026-11-25.

P = p/c^2 and A = 4*pi*G*p*r^3/c^4 (c != 0 for source interpretation).
The functions encode the printed right-hand sides of p'/c^2, as real
rational expressions. P and A are independent real variables in the general
lemmas; physical pressure in (115) is epsilon*p, not P.
The point lemma checks A = 3*m*P/rho for its chosen nonzero rho, but not
(117) with G, pi and c, which are absent from this formalization.

Regularity assumptions exclude r = 0, r - 2*m*epsilon = 0 and
r + 2*m*epsilon = 0; the strict
sign theorem additionally assumes positive r, m, rho, epsilon, nonnegative
P, A, and 2*m*epsilon < r. Regularity is not a weak-field smallness bound.
The remainder theorem is an exact identity, not a formal limit theorem or
an error bound for replacing the volume ratio by 1 in (124).
No field-equation derivation, geometric solution, or empirical validation.

The five proofs are preserved from the archived TOVCandidate module;
only names and this documentation changed. Axiom output is in Audit.lean.
-/
namespace JanusAudit

noncomputable def tovPlus (r m rho P A e : ℝ) : ℝ :=
  -((m + e*A) * (rho + e*P)) / (r * (r - 2*m*e))

noncomputable def tovMinus (r m rho P A e : ℝ) : ℝ :=
  -((m - e*A) * (rho - e*P)) / (r * (r + 2*m*e))

def tovObstruction (r m rho P A e : ℝ) : ℝ :=
  r*(m*P + A*rho) + 2*m^2*rho + 2*m*A*P*e^2

theorem tov_difference (r m rho P A e : ℝ)
    (hr : r ≠ 0) (hm : r - 2*m*e ≠ 0) (hp : r + 2*m*e ≠ 0) :
    tovPlus r m rho P A e - tovMinus r m rho P A e =
      -2*e*tovObstruction r m rho P A e / (r*(r-2*m*e)*(r+2*m*e)) := by
  unfold tovPlus tovMinus tovObstruction
  field_simp [hr, hm, hp]
  ring

theorem tov_compatibility_iff (r m rho P A e : ℝ)
    (hr : r ≠ 0) (hm : r - 2*m*e ≠ 0) (hp : r + 2*m*e ≠ 0) :
    tovPlus r m rho P A e = tovMinus r m rho P A e ↔
      e = 0 ∨ tovObstruction r m rho P A e = 0 := by
  rw [← sub_eq_zero, tov_difference r m rho P A e hr hm hp]
  have hd : r*(r-2*m*e)*(r+2*m*e) ≠ 0 := mul_ne_zero (mul_ne_zero hr hm) hp
  rw [div_eq_zero_iff]
  simp [hd, mul_eq_zero]

theorem tov_strict_difference (r m rho P A e : ℝ)
    (hr : 0 < r) (hm : 0 < m) (hrho : 0 < rho)
    (hP : 0 ≤ P) (hA : 0 ≤ A) (he : 0 < e)
    (hreg : 2*m*e < r) :
    tovPlus r m rho P A e < tovMinus r m rho P A e := by
  have hminus : 0 < r-2*m*e := sub_pos.mpr hreg
  have hplus : 0 < r+2*m*e := by positivity
  have hB : 0 < tovObstruction r m rho P A e := by
    unfold tovObstruction
    have h1 : 0 ≤ r*(m*P + A*rho) := by positivity
    have h2 : 0 < 2*m^2*rho := by positivity
    have h3 : 0 ≤ 2*m*A*P*e^2 := by positivity
    linarith
  have hnum : -2*e*tovObstruction r m rho P A e < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) he) hB
  have hden : 0 < r*(r-2*m*e)*(r+2*m*e) := by positivity
  have hd := tov_difference r m rho P A e (ne_of_gt hr) (ne_of_gt hminus) (ne_of_gt hplus)
  have hneg := div_neg_of_neg_of_pos hnum hden
  linarith

theorem tov_first_order_remainder (r m rho P A e : ℝ)
    (hr : r ≠ 0) (hm : r - 2*m*e ≠ 0) (hp : r + 2*m*e ≠ 0) :
    tovPlus r m rho P A e - tovMinus r m rho P A e +
      2*e*(r*(m*P + A*rho) + 2*m^2*rho)/r^3 =
    -4*m*e^3*(A*P*r^2 + 2*m*(r*(m*P + A*rho) + 2*m^2*rho)) /
      (r^3*(r-2*m*e)*(r+2*m*e)) := by
  unfold tovPlus tovMinus
  field_simp [hr, hm, hp]
  ring

theorem tov_regular_exact_point :
    0 < (1:ℝ) - 2*(1/10)*(1/100) ∧
    0 < (1:ℝ) + 2*(1/10)*(1/100) ∧
    (3/1000:ℝ) = 3*(1/10)*(1/100)/1 ∧
    tovPlus 1 (1/10) 1 (1/100) (3/1000) (1/100) = -100040003/998000000 ∧
    tovMinus 1 (1/10) 1 (1/100) (3/1000) (1/100) = -33320001/334000000 ∧
    tovPlus 1 (1/10) 1 (1/100) (3/1000) (1/100) -
      tovMinus 1 (1/10) 1 (1/100) (3/1000) (1/100) = -40000001/83333000000 ∧
    tovPlus 1 (1/10) 1 (1/100) (3/1000) (1/100) -
      tovMinus 1 (1/10) 1 (1/100) (3/1000) (1/100) < 0 := by
  norm_num [tovPlus, tovMinus]

end JanusAudit
