import Threshold
namespace EnincaVortex.Engine
open intervalIntegral
variable {α β p q : ℝ → ℝ} {H G J K a b B : ℝ}

-- Signed integrals allow either sign of the change in each boundary pressure.
theorem budget (ca : Continuous α) (cb : Continuous β)
    (f : Flow α p J a B H) (g : Flow β q K b B G) :
    (K/b)^2 - (J/a)^2 =
      (head β H (p 0) - head α H (p 0)) +
      head β G H - head β (q 0) (p 0) + ((K/B)^2 - (J/B)^2)/2 := by
  have x := integral_add_adjacent_intervals
    (cb.intervalIntegrable (μ := MeasureTheory.volume) (p 0) (q 0)) (cb.intervalIntegrable (q 0) G)
  have y := integral_add_adjacent_intervals
    (cb.intervalIntegrable (μ := MeasureTheory.volume) (p 0) H) (cb.intervalIntegrable H G)
  have m := f.energy ca
  have n := g.energy cb
  unfold head at *
  linarith

theorem test (ca : Continuous α) (cb : Continuous β) (hj : 0 < J) (hk : 0 < K)
    (f : Flow α p J a B H) (g : Flow β q K b B G) :
    J/a < K/b ↔ head β (q 0) (p 0) <
      (head β H (p 0) - head α H (p 0)) + head β G H + ((K/B)^2 - (J/B)^2)/2 := by
  have x := div_pos hj f.core_pos
  have y := div_pos hk g.core_pos
  have e := budget ca cb f g
  constructor <;> intro h <;> nlinarith
end EnincaVortex.Engine
