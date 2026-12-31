-- SPDX-License-Identifier: Apache-2.0
import Mathlib
namespace PNPAffineBook
structure Weight where
  a : Int
  b : Int
  u : Int
  v : Int

def full : List Weight → (List Bool → Int) → Int
  | [], f => f []
  | w :: ws, f =>
    (w.a + 2*w.u) * full ws (fun xs => f (false :: xs)) +
    (w.b + 2*w.v) * full ws (fun xs => f (true :: xs))

def trunc : List Weight → Nat → (List Bool → Int) → Int
  | [], 0, _ => 0
  | [], _+1, f => f []
  | _ :: _, 0, _ => 0
  | w :: ws, k+1, f =>
    w.a * trunc ws (k+1) (fun xs => f (false :: xs)) +
    w.b * trunc ws (k+1) (fun xs => f (true :: xs)) +
    2 * (w.u * trunc ws k (fun xs => f (false :: xs)) +
         w.v * trunc ws k (fun xs => f (true :: xs)))

theorem trunc_exact_mod (ws : List Weight) (k : Nat) (f : List Bool → Int) :
    ∃ z : Int, full ws f = trunc ws k f + (2 : Int)^k * z := by
  induction ws generalizing k f with
  | nil =>
    cases k with
    | zero => exact ⟨f [], by simp [full, trunc]⟩
    | succ k => exact ⟨0, by simp [full, trunc]⟩
  | cons w ws ih =>
    cases k with
    | zero => exact ⟨full (w :: ws) f, by simp [trunc]⟩
    | succ k =>
      obtain ⟨z0,h0⟩ := ih (k+1) (fun xs => f (false :: xs))
      obtain ⟨z1,h1⟩ := ih (k+1) (fun xs => f (true :: xs))
      obtain ⟨z2,h2⟩ := ih k (fun xs => f (false :: xs))
      obtain ⟨z3,h3⟩ := ih k (fun xs => f (true :: xs))
      refine ⟨w.a*z0 + w.b*z1 + w.u*z2 + w.v*z3, ?_⟩
      simp only [full, trunc, pow_succ] at *
      linear_combination w.a*h0 + w.b*h1 + 2*w.u*h2 + 2*w.v*h3

end PNPAffineBook
#print axioms PNPAffineBook.trunc_exact_mod
