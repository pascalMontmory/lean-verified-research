# Transfer/SparseThreshold — source et preuves en Markdown

[Source Lean](SparseThreshold.lean) · [Formules et portée](../../docs/filtered-twin-primes.md) · [Reçu de vérification](../../verification/README.md)

Ce document contient **la source complète**, déclarations, hypothèses et preuves, pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format n'ajoute aucune preuve.

- SHA-256 de la source : `1e35440bbec34b825346414789d7b740bd7ccfea08c9940c4a518050cd8efc05`.
- Déclarations de ce fichier dans le catalogue : **23**.
- Recompilation et audit du projet terminés : `2026-12-09T23:31:54.892339+00:00`.

## Énoncés indexés

- `TwinTransfer.boundedRawFilter_count_le`
- `TwinTransfer.boundedRawFilter_normalized_zero`
- `TwinTransfer.boundedRawFilter_support`
- `TwinTransfer.collatzStep_pos`
- `TwinTransfer.count_le_small_add_exceptions`
- `TwinTransfer.criticalScore_bounds`
- `TwinTransfer.fast_hit_log_bound`
- `TwinTransfer.firstHit_start_bound`
- `TwinTransfer.iterate_collatz_pos`
- `TwinTransfer.le_twice_collatzStep`
- `TwinTransfer.log_sq_div_rpow_tendsto_zero`
- `TwinTransfer.natural_power_bound_negligible`
- `TwinTransfer.negligible_of_exception_bound`
- `TwinTransfer.orbitLower_of_multiplicative`
- `TwinTransfer.power_saving_negligible`
- `TwinTransfer.rawFilter_log_bound`
- `TwinTransfer.raw_twins_negligible_from_orbit_input`
- `TwinTransfer.raw_twins_zero_from_inselmann`
- `TwinTransfer.raw_twins_zero_of_power_exceptions`
- `TwinTransfer.sparseOrbitLower_of_inselmann_input`
- `TwinTransfer.sqrt_three_log_rate`
- `TwinTransfer.start_le_iterate_scale`
- `TwinTransfer.supercritical_raw_twins_zero`

## Portée enregistrée

Fixed-horizon support bounds, zero normalized limits and conditional power-saving consequences. The Inselmann source theorem remains an explicit hypothesis, not a proved Lean result here.

Les commentaires de provenance et de réception sont conservés tels quels. Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas une nouvelle admission scientifique.

## Source intégrale

````lean
import Transfer.CollatzCutoff
import Transfer.Limits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace TwinTransfer
open Filter
open scoped Topology BigOperators Classical
noncomputable section

theorem le_twice_collatzStep (n : ℕ) : n ≤ 2 * collatzStep n := by
  unfold collatzStep
  split_ifs with h
  · omega
  · omega

theorem collatzStep_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  have := le_twice_collatzStep n
  omega

theorem iterate_collatz_pos {n : ℕ} (hn : 0 < n) (t : ℕ) :
    0 < (collatzStep^[t]) n := by
  induction t with
  | zero => simpa using hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact collatzStep_pos ih

theorem start_le_iterate_scale (n t : ℕ) : n ≤ 2^t * (collatzStep^[t]) n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have h := Nat.mul_le_mul_left (2^t) (le_twice_collatzStep ((collatzStep^[t]) n))
    nlinarith

theorem firstHit_start_bound {B n t : ℕ} (ht : firstHit B n t) :
    n ≤ B * 2^t := by
  calc
    n ≤ 2^t * (collatzStep^[t]) n := start_le_iterate_scale n t
    _ ≤ 2^t * B := Nat.mul_le_mul_left _ ht.1
    _ = B * 2^t := Nat.mul_comm _ _

theorem boundedRawFilter_support {B a b H n : ℕ}
    (h : boundedRawFilter B a b H n) : n ≤ B * 2^H := by
  obtain ⟨_, t, htH, _, _, ht, _, _, _⟩ := h
  exact le_trans (firstHit_start_bound ht)
    (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by norm_num) htH))

theorem boundedRawFilter_count_le (B a b H X : ℕ) :
    countOn (Finset.Icc 1 X) (fun n => Twin n ∧ boundedRawFilter B a b H n)
      ≤ B * 2^H := by
  unfold countOn
  calc
    _ ≤ (Finset.Icc 1 (B*2^H)).card := Finset.card_le_card (by
      intro n hn
      simp only [Finset.mem_filter] at hn
      obtain ⟨hn, _, hf⟩ := hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, boundedRawFilter_support hf⟩)
    _ = B * 2^H := by simp

/-- Logarithmic lower half of an orbit approximation. This is an explicit
input; no external Collatz density theorem is postulated in this file. -/
def OrbitLower (γ ε : ℝ) (n : ℕ) : Prop :=
  ∀ t : ℕ, (t : ℝ) ≤ (Real.log n / Real.log 2) / γ →
    (1-ε) * Real.log n - (γ*t)*Real.log 2 ≤ Real.log ((collatzStep^[t]) n)

/-- A fast hit on a good orbit forces a bound on its starting point. -/
theorem fast_hit_log_bound {B n t : ℕ} {α γ ε : ℝ}
    (hn : 0 < n) (ht : 0 < t) (hγ : 0 < γ) (hγα : γ ≤ α)
    (hhit : firstHit B n t)
    (hscore : α ≤ (Real.log n / Real.log 2) / t)
    (hgood : OrbitLower γ ε n) :
    (1-ε-γ/α) * Real.log n ≤ Real.log B := by
  have hα : 0 < α := lt_of_lt_of_le hγ hγα
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : (α*t)*Real.log 2 ≤ Real.log n :=
    (le_div_iff hl2).mp ((le_div_iff ht').mp hscore)
  have hphase : (t : ℝ) ≤ (Real.log n / Real.log 2) / γ := by
    apply (le_div_iff hγ).mpr
    apply (le_div_iff hl2).mpr
    have hg := mul_le_mul_of_nonneg_right hγα (le_of_lt ht')
    have := mul_le_mul_of_nonneg_right hg (le_of_lt hl2)
    nlinarith
  have hg := hgood t hphase
  have hp : (0 : ℝ) < (collatzStep^[t]) n := by
    exact_mod_cast iterate_collatz_pos hn t
  have hlog := Real.log_le_log hp (show ((collatzStep^[t]) n : ℝ) ≤ B by exact_mod_cast hhit.1)
  have hm : (γ*t)*Real.log 2 ≤ (γ/α)*Real.log n := by
    calc
      (γ*t)*Real.log 2 = (γ/α)*((α*t)*Real.log 2) := by field_simp; ring
      _ ≤ (γ/α)*Real.log n := mul_le_mul_of_nonneg_left hs (le_of_lt (div_pos hγ hα))
  nlinarith

/-- Application to the actual integer-encoded raw filter. -/
theorem rawFilter_log_bound {B a b n : ℕ} {γ ε : ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (hγα : γ ≤ (a : ℝ)/b)
    (hfilter : rawFilter B a b n) (hgood : OrbitLower γ ε n) :
    (1-ε-γ/((a : ℝ)/b)) * Real.log n ≤ Real.log B := by
  obtain ⟨hB, t, _, ht, _, hs, _⟩ := hfilter
  have hn : 0 < n := by omega
  have htpos := firstHit_time_pos hB ht
  exact fast_hit_log_bound hn htpos hγ hγα ht
    ((integer_score_iff_log_score hb hn htpos).mp hs) hgood

/-- The finite union bound needed to pass from good orbits to selected primes. -/
theorem count_le_small_add_exceptions (P Good : ℕ → Prop) (N X : ℕ)
    (h : ∀ n, N < n → P n → ¬Good n) :
    countOn (Finset.Icc 1 X) P ≤
      N + countOn (Finset.Icc 1 X) (fun n => ¬Good n) := by
  classical
  unfold countOn
  calc
    _ ≤ ((Finset.Icc 1 N) ∪ ((Finset.Icc 1 X).filter (fun n => ¬Good n))).card :=
      Finset.card_le_card (by
        intro n hn
        obtain ⟨hn, hp⟩ := Finset.mem_filter.mp hn
        by_cases hnN : n ≤ N
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hnN⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h n (by omega) hp⟩))
    _ ≤ (Finset.Icc 1 N).card + ((Finset.Icc 1 X).filter (fun n => ¬Good n)).card :=
      Finset.card_union_le _ _
    _ = _ := by
      simp only [Nat.card_Icc, Nat.add_sub_cancel]
      congr 1
      apply congrArg Finset.card
      ext n
      simp

/-- No density independence hypothesis is needed: containment in a sparse
exceptional set already suffices. The exceptional-set limit is explicit. -/
theorem negligible_of_exception_bound (N E scale : ℕ → ℝ) (C : ℝ)
    (hN : ∀ x, 0 ≤ N x) (hbound : ∀ x, N x ≤ C + E x)
    (hscale : Tendsto scale atTop atTop) (hpos : ∀ᶠ x in atTop, 0 < scale x)
    (hE : Tendsto (fun x => E x / scale x) atTop (𝓝 0)) :
    Tendsto (fun x => N x / scale x) atTop (𝓝 0) := by
  have hC : Tendsto (fun x => C / scale x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hscale)
  have hu : Tendsto (fun x => (C+E x)/scale x) atTop (𝓝 0) := by
    simpa [add_div] using hC.add hE
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hpos] with x hx
    exact div_nonneg (hN x) (le_of_lt hx)
  · filter_upwards [hpos] with x hx
    exact div_le_div_of_nonneg_right (hbound x) (le_of_lt hx)

def criticalScore : ℝ := 1 - Real.log 3 / (2 * Real.log 2)

theorem criticalScore_bounds : (1:ℝ)/5 < criticalScore ∧ criticalScore < (1:ℝ)/4 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow := Real.log_lt_log (by norm_num : (0:ℝ) < 3^5) (by norm_num : (3:ℝ)^5 < 2^8)
  have hupp := Real.log_lt_log (by norm_num : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 < 3^2)
  simp only [Real.log_pow, Nat.cast_ofNat] at hlow hupp
  have hden : 2 * Real.log 2 ≠ 0 := ne_of_gt (by positivity)
  have heq := div_mul_cancel₀ (Real.log 3) hden
  unfold criticalScore
  constructor <;> nlinarith

theorem log_sq_div_rpow_tendsto_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun x : ℝ => (Real.log x)^2 / x^d) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_rpow_atTop (2:ℝ) hd).tendsto_div_nhds_zero

/-- Every fixed positive power saving is sufficient at the twin-prime scale. -/
theorem power_saving_negligible {d : ℝ} (hd : 0 < d) (C K : ℝ) :
    Tendsto (fun x : ℝ => (K + C*x^(1-d)) * (Real.log x)^2 / x) atTop (𝓝 0) := by
  have h1 := (log_sq_div_rpow_tendsto_zero (by norm_num : (0:ℝ)<1)).const_mul K
  have h2 := (log_sq_div_rpow_tendsto_zero hd).const_mul C
  have h := h1.add h2
  simp only [mul_zero, add_zero, Real.rpow_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hp : x^(1-d) = x / x^d := by rw [Real.rpow_sub hx, Real.rpow_one]
  rw [hp]
  field_simp [ne_of_gt hx, ne_of_gt (Real.rpow_pos_of_pos hx d)]
  ring

theorem natural_power_bound_negligible (N : ℕ → ℕ) {d : ℝ} (hd : 0 < d) (C K : ℝ)
    (hbound : ∀ X : ℕ, 1 ≤ X → (N X : ℝ) ≤ K + C*(X:ℝ)^(1-d)) :
    Tendsto (fun X : ℕ => (N X : ℝ) * (Real.log X)^2 / X) atTop (𝓝 0) := by
  have hu := (power_saving_negligible hd C K).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Filter.eventually_of_forall (fun X => by positivity)
  · filter_upwards [eventually_ge_atTop 1] with X hX
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hbound X hX) (sq_nonneg _)) (Nat.cast_nonneg _)

theorem boundedRawFilter_normalized_zero (B a b H : ℕ) :
    Tendsto (fun X : ℕ =>
      (countOn (Finset.Icc 1 X) (fun n => Twin n ∧ boundedRawFilter B a b H n) : ℝ)
        * (Real.log X)^2 / X) atTop (𝓝 0) := by
  apply natural_power_bound_negligible _ (by norm_num : (0:ℝ)<1) 0 (B*2^H:ℕ)
  intro X _
  simpa only [zero_mul, add_zero] using
    (show (countOn (Finset.Icc 1 X) (fun n => Twin n ∧ boundedRawFilter B a b H n) : ℝ)
      ≤ (B*2^H:ℕ) by exact_mod_cast boundedRawFilter_count_le B a b H X)

/-- Source theorem in exactly the form needed: a power bound on exceptions
to the logarithmic lower orbit estimate. It is an explicit hypothesis. -/
def SparseOrbitLower (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C d : ℝ, 0 < d ∧ ∀ X : ℕ, 1 ≤ X →
    (countOn (Finset.Icc 1 X) (fun n => ¬OrbitLower γ ε n) : ℝ) ≤ C*(X:ℝ)^(1-d)

theorem raw_twins_zero_of_power_exceptions (B a b : ℕ) (γ ε C d : ℝ)
    (hb : 0 < b) (hγ : 0 < γ) (hγα : γ ≤ (a:ℝ)/b)
    (hgap : 0 < 1-ε-γ/((a:ℝ)/b)) (hd : 0 < d)
    (hE : ∀ X : ℕ, 1 ≤ X →
      (countOn (Finset.Icc 1 X) (fun n => ¬OrbitLower γ ε n) : ℝ) ≤ C*(X:ℝ)^(1-d)) :
    Tendsto (fun X : ℕ =>
      (countOn (Finset.Icc 1 X) (fun n => Twin n ∧ rawFilter B a b n) : ℝ)
        * (Real.log X)^2 / X) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => (1-ε-γ/((a:ℝ)/b))*Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hgap
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog.eventually (eventually_gt_atTop (Real.log B)))
  apply natural_power_bound_negligible _ hd C N
  intro X hX
  have hcount := count_le_small_add_exceptions
    (fun n => Twin n ∧ rawFilter B a b n) (OrbitLower γ ε) N X (by
      intro n hn hp hg
      exact (not_le_of_gt (hN n (le_of_lt hn))) (rawFilter_log_bound hb hγ hγα hp.2 hg))
  have hcount' :
      (countOn (Finset.Icc 1 X) (fun n => Twin n ∧ rawFilter B a b n) : ℝ) ≤
        N + (countOn (Finset.Icc 1 X) (fun n => ¬OrbitLower γ ε n) : ℝ) := by
    exact_mod_cast hcount
  exact le_trans hcount' (add_le_add_left (hE X hX) _)

/-- Corollary of the sparse-orbit source input, for every supercritical
rational threshold of the repository's raw filter. -/
theorem supercritical_raw_twins_zero (B a b : ℕ) (γ : ℝ)
    (hb : 0 < b) (hγ : 0 < γ) (hγα : γ < (a:ℝ)/b)
    (hsource : SparseOrbitLower γ) :
    Tendsto (fun X : ℕ =>
      (countOn (Finset.Icc 1 X) (fun n => Twin n ∧ rawFilter B a b n) : ℝ)
        * (Real.log X)^2 / X) atTop (𝓝 0) := by
  have hα : 0 < (a:ℝ)/b := lt_trans hγ hγα
  have hr : γ/((a:ℝ)/b) < 1 := (div_lt_one hα).mpr hγα
  let ε := (1-γ/((a:ℝ)/b))/2
  have he : 0 < ε := by dsimp [ε]; linarith
  have hgap : 0 < 1-ε-γ/((a:ℝ)/b) := by dsimp [ε]; linarith
  obtain ⟨C,d,hd,hE⟩ := hsource ε he
  exact raw_twins_zero_of_power_exceptions B a b γ ε C d hb hγ (le_of_lt hγα) hgap hd hE

def MultiplicativeOrbitLower (ε : ℝ) (n : ℕ) : Prop :=
  ∀ t : ℕ, (t : ℝ) ≤ (Real.log n / Real.log 2) / criticalScore →
    (Real.sqrt 3 / 2)^t * (n:ℝ)^(1-ε) ≤ ((collatzStep^[t]) n : ℝ)

theorem sqrt_three_log_rate :
    Real.log (Real.sqrt 3 / 2) = -criticalScore * Real.log 2 := by
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by norm_num)]
  unfold criticalScore
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
  ring

theorem orbitLower_of_multiplicative {n : ℕ} {ε : ℝ} (hn : 0 < n)
    (h : MultiplicativeOrbitLower ε n) : OrbitLower criticalScore ε n := by
  intro t ht
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hp : (0:ℝ)<(Real.sqrt 3 / 2)^t * (n:ℝ)^(1-ε) :=
    mul_pos (pow_pos (by positivity) _) (Real.rpow_pos_of_pos hn' _)
  have hl := Real.log_le_log hp (h t ht)
  rw [Real.log_mul (ne_of_gt (pow_pos (by positivity : (0:ℝ)<Real.sqrt 3 / 2) _))
      (ne_of_gt (Real.rpow_pos_of_pos hn' _)),
    Real.log_pow, Real.log_rpow hn', sqrt_three_log_rate] at hl
  nlinarith

/-- The lower-bound and exceptional-count consequence of Inselmann 2.18.
The theorem's proof is external and remains an explicit source input. -/
def InselmannLowerInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C d : ℝ, 0 < d ∧ ∀ X : ℕ, 1 ≤ X →
    (countOn (Finset.Icc 1 X) (fun n => ¬MultiplicativeOrbitLower ε n) : ℝ)
      ≤ C*(X:ℝ)^(1-d)

theorem sparseOrbitLower_of_inselmann_input (hsource : InselmannLowerInput) :
    SparseOrbitLower criticalScore := by
  intro ε he
  obtain ⟨C,d,hd,hbound⟩ := hsource ε he
  refine ⟨C,d,hd,?_⟩
  intro X hX
  have hc : countOn (Finset.Icc 1 X) (fun n => ¬OrbitLower criticalScore ε n) ≤
      countOn (Finset.Icc 1 X) (fun n => ¬MultiplicativeOrbitLower ε n) := by
    unfold countOn
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, fun hm => hn.2 (orbitLower_of_multiplicative ?_ hm)⟩
    have := (Finset.mem_Icc.mp hn.1).1
    omega
  exact le_trans (by exact_mod_cast hc) (hbound X hX)

theorem raw_twins_zero_from_inselmann (B a b : ℕ) (hb : 0 < b)
    (hthreshold : criticalScore < (a:ℝ)/b) (hsource : InselmannLowerInput) :
    Tendsto (fun X : ℕ =>
      (countOn (Finset.Icc 1 X) (fun n => Twin n ∧ rawFilter B a b n) : ℝ)
        * (Real.log X)^2 / X) atTop (𝓝 0) := by
  exact supercritical_raw_twins_zero B a b criticalScore hb
    (lt_trans (by norm_num) criticalScore_bounds.1) hthreshold
    (sparseOrbitLower_of_inselmann_input hsource)

/-- The external input here is negligibility of the exceptional orbits.
The count is the repository's real raw-filtered twin count. -/
theorem raw_twins_negligible_from_orbit_input (B a b : ℕ) (γ ε : ℝ)
    (scale : ℕ → ℝ) (hb : 0 < b) (hγ : 0 < γ) (hγα : γ ≤ (a:ℝ)/b)
    (hgap : 0 < 1-ε-γ/((a:ℝ)/b))
    (hscale : Tendsto scale atTop atTop) (hpos : ∀ᶠ x in atTop, 0 < scale x)
    (hE : Tendsto (fun X =>
      (countOn (Finset.Icc 1 X) (fun n => ¬OrbitLower γ ε n) : ℝ) / scale X)
      atTop (𝓝 0)) :
    Tendsto (fun X =>
      (countOn (Finset.Icc 1 X) (fun n => Twin n ∧ rawFilter B a b n) : ℝ) / scale X)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => (1-ε-γ/((a:ℝ)/b))*Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hgap
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog.eventually (eventually_gt_atTop (Real.log B)))
  apply negligible_of_exception_bound _ _ _ (N:ℝ) (fun _ => Nat.cast_nonneg _) _ hscale hpos hE
  intro X
  have hcount := count_le_small_add_exceptions
    (fun n => Twin n ∧ rawFilter B a b n) (OrbitLower γ ε) N X (by
      intro n hn hp hg
      exact (not_le_of_gt (hN n (le_of_lt hn))) (rawFilter_log_bound hb hγ hγα hp.2 hg))
  exact_mod_cast hcount

end
end TwinTransfer
````
