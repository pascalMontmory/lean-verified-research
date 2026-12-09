import CollatzMontmory.BoundChange

/-! Kernel-evaluated finite certificates. These are exact checks of the stated
finite sets, never an extrapolation to all starting integers. -/
namespace CollatzMontmory
open TwinTransfer

def reachesWithin (B n : ℕ) : ℕ → Bool
  | 0 => decide (n ≤ B)
  | h+1 => decide (n ≤ B) || reachesWithin B (collatzStep n) h

theorem reachesWithin_iff (B n h : ℕ) : reachesWithin B n h = true ↔
    ∃ t ≤ h, (collatzStep^[t]) n ≤ B := by
  induction h generalizing n with
  | zero => simp [reachesWithin]
  | succ h ih =>
    simp only [reachesWithin,Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (hn | ⟨t,ht,hit⟩)
      · exact ⟨0,by omega,hn⟩
      · exact ⟨t+1,by omega,by simpa [Function.iterate_succ_apply] using hit⟩
    · rintro ⟨t,ht,hit⟩
      cases t with
      | zero => exact Or.inl hit
      | succ t => exact Or.inr ⟨t,by omega,by simpa [Function.iterate_succ_apply] using hit⟩

set_option maxRecDepth 8192 in
theorem below89_certificate :
    ∀ n : Fin 89, reachesWithin 1 (n.val+1) 73 = true := by decide

theorem below89_firstHit (n : ℕ) (hn : 1 ≤ n) (hB : n ≤ 89) :
    ∃ t ≤ 73, firstHit 1 n t := by
  let i : Fin 89 := ⟨n-1,by omega⟩
  have he : i.val+1 = n := by dsimp [i]; omega
  have h := below89_certificate i
  rw [he,reachesWithin_iff] at h
  obtain ⟨k,hk,hreach⟩ := h
  obtain ⟨t,ht,hfirst⟩ := firstHit_of_reachable hreach
  exact ⟨t,le_trans ht hk,hfirst⟩

set_option maxRecDepth 8192 in
theorem bound89_sharp : firstHit 1 73 73 := by
  constructor
  · decide
  · have h : ∀ s : Fin 73, 1 < (collatzStep^[s.val]) 73 := by decide
    intro s hs
    exact h ⟨s,hs⟩

theorem bound89_transfer {n k : ℕ} (hn : 0 < n) (hk : firstHit 89 n k) :
    ∃ t ≤ k+73, firstHit 1 n t := by
  have he := firstHit_entrance_bounds hn hk
  obtain ⟨l,hl,hfirst⟩ := below89_firstHit _ he.1 he.2
  exact ⟨k+l,by omega,firstHit_concat (by decide) hk hfirst⟩

end CollatzMontmory
