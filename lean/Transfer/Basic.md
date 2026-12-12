# Transfer/Basic — source et preuves en Markdown

[Source Lean](Basic.lean) · [Formules et portée](../../docs/filtered-twin-primes.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `0b9fb41bcf227aa455eb7087f3a4fdaba480a7527e433fef9127490403aac0fe`.
- Déclarations de ce fichier dans le catalogue : **12**.
- Recompilation et audit du projet terminés : `2026-12-12T01:00:57.680202+00:00`.

## Énoncés indexés

- `TwinTransfer.conditional_coefficient`
- `TwinTransfer.different_joint_counts`
- `TwinTransfer.filtered_twin_count_eq_sieve`
- `TwinTransfer.prime_of_no_small_prime_divisor`
- `TwinTransfer.prod_indicators`
- `TwinTransfer.reconstruction_error`
- `TwinTransfer.residue_summary_card`
- `TwinTransfer.residue_summary_injective`
- `TwinTransfer.same_local_marginals`
- `TwinTransfer.sum_by_summary`
- `TwinTransfer.twin_iff_survives`
- `TwinTransfer.two_block_separation`

## Portée enregistrée

Exact finite prime sieve, twin-prime counting, separation and reconstruction identities; residue injectivity and counterexample to reconstructing joint counts from local marginals.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Mathlib.Data.Nat.Prime
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

/-! Exact finite statements. No infinitude or asymptotic assumption is introduced. -/
namespace TwinTransfer
open scoped BigOperators Classical
noncomputable section

def Twin (n : ℕ) : Prop := Nat.Prime n ∧ Nat.Prime (n + 2)

def Survives (z n : ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → q ≤ z → ¬ q ∣ n ∧ ¬ q ∣ n + 2

/-- Below z², a composite integer has a prime divisor at most z. -/
theorem prime_of_no_small_prime_divisor {z n : ℕ}
    (hn : 2 ≤ n) (hbound : n ≤ z * z)
    (h : ∀ q : ℕ, Nat.Prime q → q ≤ z → ¬ q ∣ n) : Nat.Prime n := by
  by_contra hnp
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
  have hz : Nat.minFac n ≤ z := by nlinarith
  exact h _ hp hz (Nat.minFac_dvd n)

/-- The lower boundary excludes the small primes eliminated by the sieve itself. -/
theorem twin_iff_survives {z n : ℕ} (hz : 2 ≤ z)
    (hn : z < n) (hbound : n + 2 ≤ z * z) : Twin n ↔ Survives z n := by
  constructor
  · rintro ⟨hp, hp2⟩ q hq hqz
    exact ⟨Nat.prime_def_lt'.mp hp |>.2 q hq.two_le (by omega),
      Nat.prime_def_lt'.mp hp2 |>.2 q hq.two_le (by omega)⟩
  · intro h
    exact ⟨prime_of_no_small_prime_divisor (by omega) (by omega)
      (fun q hq hqz => (h q hq hqz).1),
      prime_of_no_small_prime_divisor (by omega) hbound
      (fun q hq hqz => (h q hq hqz).2)⟩

noncomputable def countOn (S : Finset ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact (S.filter P).card

theorem filtered_twin_count_eq_sieve (S : Finset ℕ) (W : ℕ → Prop)
    {z : ℕ} (hz : 2 ≤ z)
    (hS : ∀ n ∈ S, z < n ∧ n + 2 ≤ z * z) :
    countOn S (fun n => Twin n ∧ W n) =
      countOn S (fun n => Survives z n ∧ W n) := by
  classical
  unfold countOn
  congr 1
  ext n
  by_cases hn : n ∈ S
  · simp only [Finset.mem_filter, hn, true_and]
    rw [twin_iff_survives hz (hS n hn).1 (hS n hn).2]
  · simp [hn]

/-- Indicator products encode the joint event exactly, without independence. -/
theorem prod_indicators {α : Type*} (S : Finset α) (P : α → Prop) :
    (∏ q ∈ S, (if P q then (1 : ℚ) else 0)) =
      if ∀ q ∈ S, P q then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha, Finset.forall_mem_insert, ih]
    by_cases h : P a <;> by_cases hS : ∀ q ∈ S, P q <;> simp [h, hS]

/-- Regroup a finite sum by its complete shared measurement. -/
theorem sum_by_summary {α β R : Type*} [DecidableEq β] [CommSemiring R]
    (S : Finset α) (m : α → β) (f : α → R) :
    (∑ x ∈ S, f x) =
      ∑ y ∈ S.image m, ∑ x ∈ S, if m x = y then f x else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp [Finset.mem_image.mpr ⟨x, hx, rfl⟩]

/-- The two-group form of the shared-summary separation used by the manuscript. -/
theorem two_block_separation {A B I J R : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [CommSemiring R]
    (u : A → I) (v : B → J) (F : A → J → R) (G : B → I → R) :
    (∑ a : A, ∑ b : B, F a (v b) * G b (u a)) =
      ∑ i : I, ∑ j : J,
        (∑ a : {a // u a = i}, F a j) *
          (∑ b : {b // v b = j}, G b i) := by
  classical
  symm
  simp_rw [Fintype.sum_mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  apply Eq.trans ?_ (Fintype.sum_fiberwise u
    (fun a => ∑ b : B, F a (v b) * G b (u a)))
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  have hi : u a.val = i := a.property
  convert Fintype.sum_fiberwise v (fun b => F a.val (v b) * G b i) using 1
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro b _
    rw [b.property]
  · rw [hi]

/-- Exact error budget when approximate evaluations replace exact ones. -/
theorem reconstruction_error {ι : Type*} (S : Finset ι)
    (w exactValue approximateValue : ι → ℝ) (ε : ℝ)
    (herror : ∀ j ∈ S, |exactValue j - approximateValue j| ≤ ε) :
    |(∑ j ∈ S, w j * exactValue j) - (∑ j ∈ S, w j * approximateValue j)| ≤
      (∑ j ∈ S, |w j|) * ε := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ S, |w j * exactValue j - w j * approximateValue j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (herror j hj) (abs_nonneg _)

/-- A modular summary has singleton fibres on an interval shorter than its modulus. -/
theorem residue_summary_injective {W L : ℕ} (h : L ≤ W) :
    Function.Injective (fun a : Fin L => a.val % W) := by
  intro a b hab
  have ha : a.val < W := lt_of_lt_of_le a.isLt h
  have hb : b.val < W := lt_of_lt_of_le b.isLt h
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Fin.ext_iff] using hab

theorem residue_summary_card {W L : ℕ} (h : L ≤ W) :
    (Finset.univ.image (fun a : Fin L => a.val % W)).card = L := by
  rw [Finset.card_image_of_injective _ (residue_summary_injective h)]
  simp

def sampleA : Finset ℕ := {41, 45}
def sampleB : Finset ℕ := {35, 51}

def residueCount (S : Finset ℕ) (q r : ℕ) : ℕ :=
  (S.filter (fun n => n % q = r)).card

def twoPrimeSieveCount (S : Finset ℕ) : ℕ :=
  (S.filter (fun n => n % 3 ≠ 0 ∧ (n+2) % 3 ≠ 0 ∧
    n % 5 ≠ 0 ∧ (n+2) % 5 ≠ 0)).card

/-- Exact arithmetic counterexample: even the full one-prime marginals agree. -/
theorem same_local_marginals :
    sampleA.card = sampleB.card ∧
    (∀ r : Fin 3, residueCount sampleA 3 r = residueCount sampleB 3 r) ∧
    (∀ r : Fin 5, residueCount sampleA 5 r = residueCount sampleB 5 r) := by
  decide

theorem different_joint_counts :
    twoPrimeSieveCount sampleA = 1 ∧ twoPrimeSieveCount sampleB = 0 := by
  decide

/-- A proposed asymptotic coefficient is only a conditional normalization. -/
theorem conditional_coefficient {N P scale rho H e1 e2 : ℝ}
    (hscale : 0 < scale) (hP : 0 < P)
    (h1 : |N / P - rho| ≤ e1)
    (h2 : |P / scale - H| ≤ e2) :
    |N / scale - rho * H| ≤ e1 * |P / scale| + |rho| * e2 := by
  have hid : N / scale - rho * H =
      (N / P - rho) * (P / scale) + rho * (P / scale - H) := by
    field_simp [ne_of_gt hP, ne_of_gt hscale]
    ring
  rw [hid]
  calc
    _ ≤ |(N / P - rho) * (P / scale)| + |rho * (P / scale - H)| := abs_add _ _
    _ = |N / P - rho| * |P / scale| + |rho| * |P / scale - H| := by rw [abs_mul, abs_mul]
    _ ≤ e1 * |P / scale| + |rho| * e2 :=
      add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

end
end TwinTransfer
````
