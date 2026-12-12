import Comparison
namespace EnincaVortex.Thermal
open Real Set
noncomputable section

def sat (t : ℝ) := 1228 * exp (5420*(1/(28315/100)-1/t))
def vap (p q : ℝ) := p*((1/100)-q)/((632/1000)-q)
def gap (p T q : ℝ) := vap p q - sat (T+2450*q)
def eq (p T q : ℝ) := q ∈ Icc (0:ℝ) (1/100) ∧ gap p T q ≤ 0 ∧ (q=0 ∨ gap p T q=0)
def vol (p T q : ℝ) := 461*((632/1000)-q)*(T+2450*q)/(p*(101/100))

-- r is a pressure ratio. The temperature increment dominates the saturation slope.
theorem sat_ratio {r x y : ℝ} (hr : 1 < r) (hx : 0 < x)
    (hy : y ≤ 320) (d : x+20*(r-1) ≤ y) : r * sat x < sat y := by
  have l : x < y := by linarith
  have yp := hx.trans l
  have b : x*y ≤ 102400 := by nlinarith only [mul_le_mul_of_nonneg_right (l.le.trans hy) yp.le,hy]
  have s : r-1 < 5420*(1/x-1/y) := by
    rw [show 5420*(1/x-1/y) = 5420*(y-x)/(x*y) by field_simp [hx.ne',yp.ne']]
    rw [lt_div_iff (mul_pos hx yp)]
    linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hr.le),d,hr]
  have e : r < exp (5420*(1/x-1/y)) := by
    linarith only [s,add_one_le_exp (5420*(1/x-1/y))]
  unfold sat
  rw [show 5420*(1/(28315/100)-1/y) =
    5420*(1/x-1/y)+5420*(1/(28315/100)-1/x) by ring,exp_add]
  linarith only [mul_lt_mul_of_pos_right e (exp_pos (5420*(1/(28315/100)-1/x)))]

theorem onset_unique {r p T U : ℝ} (hr : 1 < r) (ht : 0 < T)
    (hu : U ≤ 290) (d : T+20*(r-1) ≤ U) (l : vap p 0 ≤ sat T) :
    vap (r*p) 0 < sat U := by
  have h := mul_le_mul_of_nonneg_left l (show 0 ≤ r by linarith)
  rw [show vap (r*p) 0 = r*vap p 0 by unfold vap; ring]
  exact h.trans_lt (sat_ratio hr ht (by linarith) d)

theorem liquid_order {p r T U a b : ℝ} (hp : 0 < p) (hr : 1 < r) (ht : 0 < T)
    (hu : U ≤ 290) (d : T+20*(r-1) ≤ U) (ea : eq p T a) (eb : eq (r*p) U b) :
    b ≤ a := by
  by_contra! h
  have va : vap p b < vap p a := by
    unfold vap
    rw [div_lt_div_iff (by linarith [eb.1.2]) (by linarith [ea.1.2])]
    linarith only [mul_pos hp (sub_pos.mpr h)]
  have s := sat_ratio hr (show 0 < T+2450*a by linarith [ea.1.1])
    (show U+2450*b ≤ 320 by linarith [eb.1.2]) (by linarith)
  have f := ea.2.1
  have g := eb.2.2.resolve_left (ea.1.1.trans_lt h).ne'
  unfold gap at f g
  rw [show vap (r*p) b = r*vap p b by unfold vap; ring] at g
  have w : vap p b < sat (T+2450*a) := by linarith
  linarith only [g,s,mul_lt_mul_of_pos_left w (show 0 < r by linarith)]

theorem volume_order {p r T U a b : ℝ} (hp : 0 < p) (hr : 1 < r) (ht : 0 < T)
    (hu : U ≤ 290) (d : T+20*(r-1) ≤ U) (upper : U < r*T)
    (ea : eq p T a) (eb : eq (r*p) U b) : vol (r*p) U b < vol p T a := by
  have ba := liquid_order hp hr ht hu d ea eb
  have rp : 0 < r := by linarith
  have t : U+2450*b < r*(T+2450*b) := by
    linarith only [upper,mul_nonneg (sub_nonneg.mpr hr.le) eb.1.1]
  have m : ((632/1000)-b)*(T+2450*b) ≤ ((632/1000)-a)*(T+2450*a) := by
    have e : 0 ≤ 2450*((632/1000)-a-b)-T := by linarith [ea.1.2,eb.1.2]
    linarith only [mul_nonneg (sub_nonneg.mpr ba) e]
  have k := mul_lt_mul_of_pos_left t (show 0 < (632/1000)-b by linarith [eb.1.2])
  have y : ((632/1000)-b)*(U+2450*b) < r*(((632/1000)-a)*(T+2450*a)) := by
    linarith only [k,mul_le_mul_of_nonneg_left m rp.le]
  unfold vol
  rw [div_lt_div_iff (mul_pos (mul_pos rp hp) (by norm_num)) (mul_pos hp (by norm_num))]
  linarith only [mul_lt_mul_of_pos_left y hp]

theorem power_order {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (n : ℕ) : x^n ≤ y^n := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact mul_le_mul ih h hx (pow_nonneg (hx.trans h) _)

-- y = U/T. The dry isentropic law gives y^7 = r^2.
theorem slope {r y T : ℝ} (hr : 1 < r) (hy : 0 < y)
    (ht : 280 ≤ T) (hu : y*T ≤ 290) (law : y^7 = r^2) :
    T+20*(r-1) ≤ y*T ∧ y*T < r*T := by
  have a : 1 < y := by
    by_contra! h
    have e := power_order hy.le h 7
    rw [one_pow,law] at e
    nlinarith only [hr,e]
  have b : y ≤ 11/10 := by linarith only [mul_le_mul_of_nonneg_left ht hy.le,hu,hy]
  have e : y < r := by
    have f : 1 < y^5 := by
      have g := power_order zero_le_one a.le 4
      rw [one_pow] at g
      linarith only [a,mul_le_mul_of_nonneg_right g hy.le]
    have g : y^2 < r^2 := by linarith only [law,mul_lt_mul_of_pos_left f (pow_pos hy 2)]
    nlinarith only [g,hy,hr]
  have r4 : r ≤ y^4 := by
    have f : r^2 ≤ (y^4)^2 := by
      linarith only [law,mul_le_mul_of_nonneg_left a.le (pow_pos hy 7).le]
    nlinarith only [f,pow_pos hy 4,hr]
  have g : y^3+y^2+y+1 ≤ 5 := by
    linarith only [power_order hy.le b 3,power_order hy.le b 2,b]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr a.le),r4,
      mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr a.le),a]
  · exact mul_lt_mul_of_pos_right e (by linarith)

theorem isentropic_volume {p r T y a b : ℝ} (hp : 0 < p) (hr : 1 < r) (hy : 0 < y)
    (ht : 280 ≤ T) (hu : y*T ≤ 290) (law : y^7 = r^2)
    (ea : eq p T a) (eb : eq (r*p) (y*T) b) :
    vol (r*p) (y*T) b < vol p T a := by
  obtain ⟨l,u⟩ := slope hr hy ht hu law
  exact volume_order hp hr (by linarith) hu l u ea eb
end
end EnincaVortex.Thermal
