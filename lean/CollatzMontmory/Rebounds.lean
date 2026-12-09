import CollatzMontmory.BoundChange

/-! Parameterized exact blocks of accelerated Collatz. The factorization
witnesses specify the block lengths; no statistical or primality claim is made. -/
namespace CollatzMontmory
open TwinTransfer

theorem rising_block {n u ell j : ℕ} (hn : n+1 = 2^ell*u) (hj : j ≤ ell) :
    (collatzStep^[j]) n + 1 = 3^j*2^(ell-j)*u := by
  induction j with
  | zero => simpa using hn
  | succ j ih =>
    have hp : ell-j = (ell-(j+1))+1 := by omega
    have hi := ih (by omega)
    have he : (collatzStep^[j]) n + 1 = 2*(3^j*2^(ell-(j+1))*u) := by
      rw [hi,hp,pow_succ]
      ring
    have ho : (collatzStep^[j]) n % 2 ≠ 0 := by omega
    rw [Function.iterate_succ_apply',collatzStep,if_neg ho]
    calc
      _ = 3*(3^j*2^(ell-(j+1))*u) := by omega
      _ = _ := by rw [pow_succ]; ring

theorem rising_prefix_odd {n u ell j : ℕ} (hn : n+1 = 2^ell*u)
    (hj : j < ell) : (collatzStep^[j]) n % 2 = 1 := by
  have hi := rising_block hn (Nat.le_of_lt hj)
  have hp : ell-j = (ell-(j+1))+1 := by omega
  have he : (collatzStep^[j]) n+1 = 2*(3^j*2^(ell-(j+1))*u) := by
    rw [hi,hp,pow_succ]
    ring
  omega

theorem peak_value {n u ell : ℕ} (hn : n+1 = 2^ell*u) :
    (collatzStep^[ell]) n+1 = 3^ell*u := by
  simpa using rising_block hn (le_refl ell)

theorem peak_even {n u ell : ℕ} (hn : n+1 = 2^ell*u) (hu : u%2 = 1) :
    (collatzStep^[ell]) n % 2 = 0 := by
  have h := congrArg (fun x : ℕ => x%2) (peak_value hn)
  change ((collatzStep^[ell]) n+1)%2 = (3^ell*u)%2 at h
  have h3 : 3^ell%2 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [Nat.mul_mod,h3,hu] at h
  norm_num at h
  omega

theorem halving_block (m d j : ℕ) (hj : j ≤ d) :
    (collatzStep^[j]) (2^d*m) = 2^(d-j)*m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : d-j = (d-(j+1))+1 := by omega
    rw [Function.iterate_succ_apply',ih (by omega),hp,pow_succ]
    have he : 2^(d-(j+1))*2*m = 2*(2^(d-(j+1))*m) := by ring
    rw [he]
    simp [collatzStep]

theorem odd_factor_orbit {n m a : ℕ} (hn : n%2 = 1) (ha : 0 < a)
    (hfactor : 2^a*m = 3*n+1) :
    (collatzStep^[a]) n = m ∧
      ∀ j : ℕ, 0 < j → j < a → (collatzStep^[j]) n % 2 = 0 := by
  cases a with
  | zero => omega
  | succ a =>
    have hstep : collatzStep n = 2^a*m := by
      unfold collatzStep
      rw [if_neg (by omega),← hfactor,pow_succ]
      rw [show 2^a*2*m = 2*(2^a*m) by ring]
      simp
    constructor
    · rw [Function.iterate_succ_apply,hstep]
      simpa using halving_block m a a (le_refl a)
    · intro j hj hja
      cases j with
      | zero => omega
      | succ j =>
        rw [Function.iterate_succ_apply,hstep,halving_block m a j (by omega)]
        have he : a-j = (a-j-1)+1 := by omega
        rw [he,pow_succ]
        rw [show 2^(a-j-1)*2*m = 2*(2^(a-j-1)*m) by ring]
        simp

theorem oddStep_is_first_odd (n : ℕ) (hn : n%2 = 1) :
    ∃ a : ℕ, 0 < a ∧ (collatzStep^[a]) n = oddStep n ∧ oddStep n % 2 = 1 ∧
      ∀ j : ℕ, 0 < j → j < a → (collatzStep^[j]) n % 2 = 0 := by
  obtain ⟨a,ha,hfactor⟩ := oddStep_power_factor n hn
  have h := odd_factor_orbit hn ha hfactor
  exact ⟨a,ha,h.1,(oddStep_pos_odd n).2,h.2⟩

theorem rebound_block {n u ell d m : ℕ} (hn : n+1 = 2^ell*u)
    (hp : 3^ell*u = 2^d*m+1) : (collatzStep^[ell+d]) n = m := by
  have hpeak : (collatzStep^[ell]) n = 2^d*m := by
    have h := peak_value hn
    omega
  rw [orbit_add,hpeak]
  simpa using halving_block m d d (le_refl d)

theorem rebound_affine_identity {n u ell d m : ℕ} (hn : n+1 = 2^ell*u)
    (hp : 3^ell*u = 2^d*m+1) :
    2^(ell+d)*m+2^ell = 3^ell*(n+1) := by
  rw [hn,pow_add]
  calc
    _ = 2^ell*(2^d*m+1) := by ring
    _ = 2^ell*(3^ell*u) := by rw [hp]
    _ = _ := by ring

theorem rebound_descent_iff {n u ell d m : ℕ} (hn : n+1 = 2^ell*u)
    (hp : 3^ell*u = 2^d*m+1) :
    m < n ↔ 3^ell*(n+1) < 2^(ell+d)*n+2^ell := by
  rw [← rebound_affine_identity hn hp,Nat.add_lt_add_iff_right]
  exact (mul_lt_mul_left (show 0 < (2:ℕ)^(ell+d) by positivity)).symm

theorem descent_mod_four (n : ℕ) (hn : 1 < n) (hr : n%4 = 1) :
    (collatzStep^[2]) n < n := by
  norm_num [Function.iterate_succ_apply',collatzStep]
  split_ifs <;> omega

theorem descent_mod_sixteen (n : ℕ) (hr : n%16 = 3) :
    (collatzStep^[4]) n < n := by
  norm_num [Function.iterate_succ_apply',collatzStep]
  split_ifs <;> omega

end CollatzMontmory
