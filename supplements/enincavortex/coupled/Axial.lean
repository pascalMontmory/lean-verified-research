import Flux
namespace EnincaVortex.Engine
open Set Real intervalIntegral
noncomputable section

variable {α β p q : ℝ → ℝ} {a b J B H U W : ℝ}

-- Reference of the pressure potential at H, same elevation.
def rim (α p : ℝ → ℝ) (H J a U : ℝ) :=
  (U^2 + (J/a)^2)/2 - head α H (p a)
def axis (α p : ℝ → ℝ) (H Z : ℝ) :=
  Z^2/2 - head α H (p 0)

theorem rim_value (f : Flow α p J a B H) (c : Continuous α) (u : ℝ) :
    rim α p H J a u = (u^2 + (J/B)^2)/2 := by
  have ha := f.core_pos
  have hb := f.fits
  have hp := ha.trans hb
  have sub : Icc a B ⊆ Icc 0 B := Icc_subset_Icc ha.le le_rfl
  have e := uIcc_of_le hb.le
  have d : ∀ r ∈ uIcc a B, HasDerivAt p (deriv p r) r :=
    fun r hr => (f.reg r (sub (e ▸ hr))).hasDerivAt
  have h := integral_comp_mul_deriv d (e.symm ▸ (f.slope.mono sub)) c
  rw [f.boundary] at h
  unfold rim head
  rw [← h,integral_congr (f := fun r => (α ∘ p) r * deriv p r)
    (g := load J a) (fun r hr => f.balance r (sub (e ▸ hr))),outer_head J a B ha hb]
  field_simp [ha.ne',hp.ne']
  ring

theorem across (f : Flow α p J a B H) (c : Continuous α) (u z : ℝ) :
    rim α p H J a u - axis α p H z = (J/a)^2 + (u^2-z^2)/2 := by
  rw [rim_value f c]
  unfold axis
  rw [f.energy c]
  ring

theorem uniform_head (f : Flow α p J a B H) (c : Continuous α) (u z : ℝ)
    (h : rim α p H J a u = axis α p H z) :
    z^2 = u^2 + 2*(J/a)^2 := by
  linarith [across f c u z]

theorem obstruction (f : Flow α p J a B H) (c : Continuous α) (u : ℝ) (hj : 0 < J) :
    axis α p H u < rim α p H J a u := by
  linarith [across f c u u, pow_pos (div_pos hj f.core_pos) 2]

theorem axial_change (f : Flow α p J a B H) (g : Flow β q J b B H)
    (c : Continuous α) (d : Continuous β) (u w : ℝ) :
    rim β q H J b w - rim α p H J a u = (w^2-u^2)/2 := by
  rw [rim_value f c,rim_value g d]
  ring

theorem same_supply (f : Flow α p J a B H) (g : Flow β q J b B H)
    (c : Continuous α) (d : Continuous β) (hu : 0 ≤ U) (hw : 0 ≤ W)
    (h : rim β q H J b W = rim α p H J a U) : W = U := by
  have e := axial_change f g c d U W
  rw [h] at e
  nlinarith
end
end EnincaVortex.Engine
