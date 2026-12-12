import Thermal
import Envelope
namespace EnincaVortex.Thermal
open EnincaVortex.Saturation EnincaVortex.Engine Set
noncomputable section

def parcel (p T : ℝ) (hp : 0 < p) (ht : 0 < T) : Parcel :=
  ⟨p,T,1/100,622/1000,1228,5420,28315/100,hp,ht,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num⟩

theorem equil_matches {p T q : ℝ} (hp : 0 < p) (ht : 0 < T) :
    eq p T q ↔ (parcel p T hp ht).Equil 2450 q := by
  have e : gap p T q = (parcel p T hp ht).gap 2450 q := by
    unfold gap vap sat Parcel.gap Parcel.vap Parcel.sat parcel
    dsimp
    ring_nf
  unfold eq Parcel.Equil
  rw [e]
  rfl

theorem equilibrium {p T : ℝ} (hp : 0 < p) (ht : 0 < T) :
    ∃! q, eq p T q := by
  simp_rw [equil_matches hp ht]
  exact (parcel p T hp ht).exists_equil (by norm_num)

theorem volume_matches {p T q : ℝ} (hp : 0 < p) (ht : 0 < T) :
    vol p T q = (parcel p T hp ht).alpha 461 2450 q := by
  unfold vol Parcel.alpha Parcel.factor parcel
  dsimp
  ring

-- Pressure decreases as pressure work increases. Extend the density
-- by clipping the pressure outside the physical interval if needed.
theorem density_order {p T q : ℝ → ℝ}
    (anti : Antitone p)
    (bounds : ∀ x, 0 < p x ∧ 280 ≤ T (p x) ∧ T (p x) ≤ 290 ∧ eq (p x) (T (p x)) (q (p x)))
    (law : ∀ x y, p x < p y → (T (p y)/T (p x))^7 = (p y/p x)^2) :
    Antitone (fun x => 1/vol (p x) (T (p x)) (q (p x))) := by
  intro x y le
  dsimp only
  rcases (anti le).eq_or_lt with h|h
  · rw [h]
  obtain ⟨px,tx,ux,ex⟩ := bounds x
  obtain ⟨py,ty,_,ey⟩ := bounds y
  have l := div_mul_cancel₀ (p x) py.ne'
  have ty' : 0 < T (p y) := by linarith
  have e := div_mul_cancel₀ (T (p x)) ty'.ne'
  have r : 1 < p x/p y := (one_lt_div py).mpr h
  have t := div_pos (show 0 < T (p x) by linarith) ty'
  have z := isentropic_volume py r t ty (by rw [e]; exact ux) (law y x h) ey
    (show eq (p x/p y*p y) (T (p x)/T (p y)*T (p y)) (q (p x)) by rw [l,e]; exact ex)
  rw [l,e] at z
  have pos : 0 < vol (p x) (T (p x)) (q (p x)) := by
    unfold vol
    exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith [ex.1.2]))
      (by linarith [ex.1.1])) (mul_pos px (by norm_num))
  exact (one_div_lt_one_div_of_lt pos z).le
end
end EnincaVortex.Thermal
