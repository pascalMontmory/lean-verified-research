# JanusAudit/TOVComparison — source et preuves en Markdown

[Source Lean](TOVComparison.lean) · [Formules et portée](../../docs/janus.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `604f2c904d43422d3dad35dcd58aa886c435165095e6c775a928b07a9a093e89`.
- Déclarations de ce fichier dans le catalogue : **5**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `JanusAudit.tov_difference`
- `JanusAudit.tov_compatibility_iff`
- `JanusAudit.tov_strict_difference`
- `JanusAudit.tov_first_order_remainder`
- `JanusAudit.tov_regular_exact_point`

## Portée enregistrée

EPJC 84:1226 (2024), publisher PDF p.20, (118),(125). Real rational right-hand sides of p'/c^2, with P=p/c^2 and A=4\*pi\*G\*p\*r^3/c^4; physical interpretation requires c!=0 and m=GM/c^2. Exact difference -2\*epsilon\*B/\[r\*(r-2\*m\*epsilon)\*(r+2\*m\*epsilon)\], B=r\*(m\*P+A\*rho)+2\*m^2\*rho+2\*m\*A\*P\*epsilon^2. Assumes r!=0 and r-2\*m\*epsilon!=0 and r+2\*m\*epsilon!=0; P,A independent real variables. No field-equation derivation, control of the omitted volume-ratio terms in (124), stellar solution or empirical validation.

EPJC 84:1226 (2024), publisher PDF p.20, (118),(125). Real rational right-hand sides of p'/c^2, with P=p/c^2 and A=4\*pi\*G\*p\*r^3/c^4; physical interpretation requires c!=0 and m=GM/c^2. Equality iff epsilon=0 or B=0, with B=r\*(m\*P+A\*rho)+2\*m^2\*rho+2\*m\*A\*P\*epsilon^2. Assumes r!=0 and r-2\*m\*epsilon!=0 and r+2\*m\*epsilon!=0; retains exceptional B=0 branch without positivity assumptions. No field-equation derivation, control of the omitted volume-ratio terms in (124), stellar solution or empirical validation.

EPJC 84:1226 (2024), publisher PDF p.20, (118),(125). Real rational right-hand sides of p'/c^2, with P=p/c^2 and A=4\*pi\*G\*p\*r^3/c^4; physical interpretation requires c!=0 and m=GM/c^2. Strict inequality tovPlus\<tovMinus deduced from r,m,rho,epsilon\>0, P,A\>=0 and 2\*m\*epsilon\<r. Positivity of B is proved from these hypotheses, not assumed. This regularity condition is not a weak-field smallness bound. No field-equation derivation, control of the omitted volume-ratio terms in (124), stellar solution or empirical validation.

EPJC 84:1226 (2024), publisher PDF p.20, (118),(125). Real rational right-hand sides of p'/c^2, with P=p/c^2 and A=4\*pi\*G\*p\*r^3/c^4; physical interpretation requires c!=0 and m=GM/c^2. Exact rational identity after subtracting the linear term: difference+2\*epsilon\*B0/r^3=-4\*m\*epsilon^3\*(A\*P\*r^2+2\*m\*B0)/(r^3\*(r-2\*m\*epsilon)\*(r+2\*m\*epsilon)), B0=r\*(m\*P+A\*rho)+2\*m^2\*rho. Assumes r!=0 and r-2\*m\*epsilon!=0 and r+2\*m\*epsilon!=0. No formal limit or uniform error bound. No field-equation derivation, control of the omitted volume-ratio terms in (124), stellar solution or empirical validation.

EPJC 84:1226 (2024), publisher PDF p.20, (118),(125). Real rational right-hand sides of p'/c^2, with P=p/c^2 and A=4\*pi\*G\*p\*r^3/c^4; physical interpretation requires c!=0 and m=GM/c^2. Closed exact rational point r=rho=1, m=1/10, P=epsilon=1/100, A=3/1000: positive internal denominator factors, reduced relation A=3\*m\*P/rho from (117), exact values and negative difference. No free hypotheses; constants substituted. Full (117) with G,pi,c and units is not formalized. No field-equation derivation, control of the omitted volume-ratio terms in (124), stellar solution or empirical validation.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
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
````
