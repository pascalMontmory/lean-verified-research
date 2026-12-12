import Boundary
namespace EnincaVortex.Engine
open Set Real intervalIntegral
noncomputable section

-- Mass flow divided by 2π, with uniform axial speed U.
def flux (α p : ℝ → ℝ) (a U : ℝ) := U * ∫ r in (0:ℝ)..a, r / α (p r)

variable {α β p q : ℝ → ℝ} {a b J B H G U W : ℝ}

theorem core_flow (f : Flow α p J a B H) (hj : 0 < J)
    (pos : ∀ x, 0 < α x) (u : ℝ) :
    flux α p a u = u * (a^4/J^2 * (p a - p 0)) := by
  have ha := f.core_pos
  have sub : Icc (0:ℝ) a ⊆ Icc 0 B := Icc_subset_Icc le_rfl f.fits.le
  have d : ∀ r ∈ uIcc 0 a, HasDerivAt p (deriv p r) r := by
    intro r hr
    rw [uIcc_of_le ha.le] at hr
    exact (f.reg r (sub hr)).hasDerivAt
  have e : ∀ r ∈ uIcc 0 a, r / α (p r) = a^4/J^2 * deriv p r := by
    intro r hr
    rw [uIcc_of_le ha.le] at hr
    have h := f.balance r (sub hr)
    rw [load,if_pos hr.2,core] at h
    rw [← mul_div_cancel_left₀ (deriv p r) (pos (p r)).ne',h]
    field_simp [ha.ne',hj.ne',(pos (p r)).ne']
    ring
  unfold flux
  rw [integral_congr (f := fun r => r / α (p r)) (g := fun r => a^4/J^2 * deriv p r) e,
      integral_const_mul,integral_eq_sub_of_hasDerivAt d
        ((f.slope.mono sub).intervalIntegrable_of_Icc ha.le)]

theorem fourth (f : Flow α p J a B H) (hj : 0 < J)
    (pos : ∀ x, 0 < α x) (u : ℝ) :
    flux α p a u * (J/a)^4 = J^2 * (u * (p a - p 0)) := by
  rw [core_flow f hj pos]
  field_simp [f.core_pos.ne',hj.ne']
  ring

theorem fixed_flow (f : Flow α p J a B H) (g : Flow β q J b B G)
    (hj : 0 < J) (pa : ∀ x, 0 < α x) (pb : ∀ x, 0 < β x)
    (m : 0 < flux α p a U) (same : flux α p a U = flux β q b W) :
    J/a < J/b ↔ U * (p a - p 0) < W * (q b - q 0) := by
  have v := fourth g hj pb W
  rw [← same] at v
  refine Iff.trans ?_ (mul_lt_mul_left (pow_pos hj 2))
  rw [← fourth f hj pa U,← v,mul_lt_mul_left m]
  have x := div_pos hj f.core_pos
  have y := div_pos hj g.core_pos
  have sq : J/a < J/b ↔ (J/a)^2 < (J/b)^2 := by
    constructor <;> intro h <;> nlinarith
  rw [sq,show (J/a)^4 = ((J/a)^2)^2 by ring, show (J/b)^4 = ((J/b)^2)^2 by ring]
  constructor <;> intro h <;> nlinarith [sq_nonneg (J/a),sq_nonneg (J/b)]

theorem split_total {M x y : ℝ} (hx : x < M) (hy : y < M) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ x+c = M ∧ y+d = M :=
  ⟨M-x,M-y,sub_pos.mpr hx,sub_pos.mpr hy,by ring,by ring⟩
end
end EnincaVortex.Engine
