import JanusAudit.FirstIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
C3, conditional scalar consequence of two assumed FLRW dust constraints.
Motivation: Petit, Margnat, Zejli, EPJC 84:1226 (2024), publisher PDF
p.16 (90),(92a),(94)-(96a), SHA256
40bb05a18a09b99901a64b885e298ae472a39aa4d59304402c3d5570024b71f2.
The constraints are audit assumptions, not equations quoted from that page.
Their analytical origin is C3 in reports/research/
20261126-positive-dust-clock-441e244/consolidation/physical-bridge.md.
E denotes E_eff, NOT the published two-sector energy identified in (94).
Derivatives use a real x; reading x as x^0 is conditional on the physical
dictionary, not a premise or conclusion of Lean. k and lam are constant
real parameters. No target
conservation law or acceleration ODE is assumed. No division by a' or E.
The tensor reduction, material closure, units and coupling identification
are outside this scalar proof. See docs/JANUS-2024-DUST-CONSTRAINTS.md.
-/

namespace JanusAudit

/-- Differentiating the temporal constraint and using the spatial constraint
forces E_eff' = 0. Positivity of a is not needed for this step. -/
theorem dust_constraints_energy_deriv_zero (a E : ℝ → ℝ) (l r k lam : ℝ)
    (hlam : lam ≠ 0)
    (hd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ a x)
    (hdd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ (deriv a) x)
    (hE : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ E x)
    (hF : ∀ x ∈ Set.Ioo l r, 3 * a x * (deriv a x ^ 2 + k) = lam * E x)
    (hS : ∀ x ∈ Set.Ioo l r,
      2 * a x * deriv (deriv a) x + deriv a x ^ 2 + k = 0)
    (x : ℝ) (hx : x ∈ Set.Ioo l r) : deriv E x = 0 := by
  have hleft := (((hd x hx).hasDerivAt.mul
    (((hdd x hx).hasDerivAt.pow 2).add_const k)).const_mul 3)
  have heq : (fun y => lam * E y) =ᶠ[nhds x]
      (fun y => 3 * (a y * (deriv a y ^ 2 + k))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    calc
      lam * E y = 3 * a y * (deriv a y ^ 2 + k) := (hF y hy).symm
      _ = 3 * (a y * (deriv a y ^ 2 + k)) := by ring
  have hid := (hleft.congr_of_eventuallyEq heq).unique
    ((hE x hx).hasDerivAt.const_mul lam)
  simp only [Nat.reduceSub, pow_one] at hid
  have hz : lam * deriv E x = 0 := by
    calc
      lam * deriv E x = 3 * (deriv a x * (deriv a x ^ 2 + k) +
        a x * (2 * deriv a x * deriv (deriv a) x)) := hid.symm
      _ = 3 * deriv a x *
        (2 * a x * deriv (deriv a) x + deriv a x ^ 2 + k) := by ring
      _ = 0 := by rw [hS x hx]; ring
  exact (mul_eq_zero.mp hz).resolve_left hlam

/-- Constancy on the open interval follows from derivative zero by the
mean value bound on convex sets. No endpoint hypotheses are used. -/
theorem dust_constraints_energy_constant (a E : ℝ → ℝ) (l r k lam : ℝ)
    (hlam : lam ≠ 0)
    (hd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ a x)
    (hdd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ (deriv a) x)
    (hE : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ E x)
    (hF : ∀ x ∈ Set.Ioo l r, 3 * a x * (deriv a x ^ 2 + k) = lam * E x)
    (hS : ∀ x ∈ Set.Ioo l r,
      2 * a x * deriv (deriv a) x + deriv a x ^ 2 + k = 0)
    (x₀ x : ℝ) (hx₀ : x₀ ∈ Set.Ioo l r) (hx : x ∈ Set.Ioo l r) :
    E x = E x₀ := by
  have hzero : ∀ y ∈ Set.Ioo l r, HasDerivAt E 0 y := by
    intro y hy
    convert (hE y hy).hasDerivAt using 1
    exact (dust_constraints_energy_deriv_zero a E l r k lam
      hlam hd hdd hE hF hS y hy).symm
  have hb := (convex_Ioo l r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hzero y hy).hasDerivWithinAt)
    (fun _ _ => (show ‖(0 : ℝ)‖ ≤ (0 : ℝ) by simp)) hx₀ hx
  have hz : ‖E x - E x₀‖ = 0 :=
    le_antisymm (by simpa using hb) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Algebraic elimination; even lam=0, E=0 and zero velocity are retained. -/
theorem dust_constraints_acceleration (a v acc E k lam : ℝ)
    (hF : 3 * a * (v ^ 2 + k) = lam * E)
    (hS : 2 * a * acc + v ^ 2 + k = 0) :
    a ^ 2 * acc = -(lam * E) / 6 := by
  nlinarith [congrArg (fun z : ℝ => a * z) hS]

/-- The temporal constraint fixes the value of the first integral once
K = -lam*E_eff/6. Only the nonzero scale factor is divided out. -/
theorem dust_constraints_first_integral (a v E k lam : ℝ) (ha : a ≠ 0)
    (hF : 3 * a * (v ^ 2 + k) = lam * E) :
    v ^ 2 = -k - 2 * (-(lam * E) / 6) / a := by
  field_simp [ha]
  nlinarith [hF]

/-- Any proposed integration constant satisfying the first integral at
one regular point is necessarily -k. This does not assume its value. -/
theorem dust_constraints_constant_selection (a v E k lam C : ℝ) (ha : a ≠ 0)
    (hF : 3 * a * (v ^ 2 + k) = lam * E)
    (hfirst : v ^ 2 = C - 2 * (-(lam * E) / 6) / a) : C = -k := by
  have h := dust_constraints_first_integral a v E k lam ha hF
  linarith

/-- C3 in the requested C²/C¹ form. The interval is nonempty; E0 and K
are produced, not assumed. All derivatives are actual `deriv` values.
Stationary points and zero effective energy are included. -/
theorem dust_constraints_C3_on_Ioo (a E : ℝ → ℝ) (l r k lam : ℝ)
    (hlr : l < r) (hlam : lam ≠ 0)
    (ha : ∀ x ∈ Set.Ioo l r, 0 < a x)
    (haC2 : ContDiffOn ℝ 2 a (Set.Ioo l r))
    (hEC1 : ContDiffOn ℝ 1 E (Set.Ioo l r))
    (hF : ∀ x ∈ Set.Ioo l r, 3 * a x * (deriv a x ^ 2 + k) = lam * E x)
    (hS : ∀ x ∈ Set.Ioo l r,
      2 * a x * deriv (deriv a) x + deriv a x ^ 2 + k = 0) :
    (∀ x ∈ Set.Ioo l r, deriv E x = 0) ∧
    ∃ E0 K : ℝ, K = -(lam * E0) / 6 ∧
      (∀ x ∈ Set.Ioo l r, E x = E0) ∧
      (∀ x ∈ Set.Ioo l r, a x ^ 2 * deriv (deriv a) x = K) ∧
      (∀ x ∈ Set.Ioo l r, deriv a x ^ 2 = -k - 2 * K / a x) ∧
      (∀ C : ℝ, (∀ x ∈ Set.Ioo l r, deriv a x ^ 2 = C - 2 * K / a x) →
        C = -k) := by
  have hd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ a x := by
    intro x hx
    exact (haC2.differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hderC1 : ContDiffOn ℝ 1 (deriv a) (Set.Ioo l r) :=
    haC2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdd : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ (deriv a) x := by
    intro x hx
    exact (hderC1.differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hE : ∀ x ∈ Set.Ioo l r, DifferentiableAt ℝ E x := by
    intro x hx
    exact (hEC1.differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  refine ⟨dust_constraints_energy_deriv_zero a E l r k lam hlam hd hdd hE hF hS, ?_⟩
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_Ioo.mpr hlr
  have hconst : ∀ x ∈ Set.Ioo l r, E x = E x₀ :=
    fun x hx => dust_constraints_energy_constant a E l r k lam
      hlam hd hdd hE hF hS x₀ x hx₀ hx
  refine ⟨E x₀, -(lam * E x₀) / 6, rfl, hconst, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hconst x hx]
    exact dust_constraints_acceleration (a x) (deriv a x) (deriv (deriv a) x)
      (E x) k lam (hF x hx) (hS x hx)
  · intro x hx
    rw [← hconst x hx]
    exact dust_constraints_first_integral (a x) (deriv a x) (E x) k lam
      (ne_of_gt (ha x hx)) (hF x hx)
  · intro C hfirst
    exact dust_constraints_constant_selection (a x₀) (deriv a x₀) (E x₀) k lam C
      (ne_of_gt (ha x₀ hx₀)) (hF x₀ hx₀) (hfirst x₀ hx₀)

end JanusAudit
