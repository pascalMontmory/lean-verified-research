import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/- Mathematical model only: this file does not formalize Python, Pallas,
   the uint32 representation, the compiler or TPU hardware. -/
namespace Exact

def encode (b : Bool) : ZMod 2 := if b then 1 else 0

theorem encode_xor (a b : Bool) :
    encode (Bool.xor a b) = encode a + encode b := by
  cases a <;> cases b <;> decide

def reduce (xs : List Bool) (acc : Bool) : Bool :=
  match xs with
  | [] => acc
  | x :: tail => reduce tail (Bool.xor acc x)

theorem reduce_correct (xs : List Bool) (acc : Bool) :
    encode (reduce xs acc) = encode acc + (xs.map encode).sum := by
  induction xs generalizing acc with
  | nil => simp [reduce]
  | cons x xs ih =>
    simp only [reduce, ih, encode_xor, List.map_cons, List.sum_cons]
    ring

theorem reduce_append (xs ys : List Bool) (acc : Bool) :
    reduce (xs ++ ys) acc = reduce ys (reduce xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x _xs ih => exact ih (Bool.xor acc x)

theorem padding_false (xs : List Bool) (acc : Bool) :
    reduce (false :: xs) acc = reduce xs acc := by
  cases acc <;> rfl

theorem duplicate_cancels (x : Bool) (xs : List Bool) (acc : Bool) :
    reduce (x :: x :: xs) acc = reduce xs acc := by
  cases x <;> cases acc <;> rfl

-- A packed word is modeled by its 32 independent Boolean bit planes.
abbrev Word := Fin 32 → Bool

def accumulate (xs : List Word) (acc : Word) : Word :=
  match xs with
  | [] => acc
  | x :: tail => accumulate tail (fun b => Bool.xor (acc b) (x b))

theorem bitplane_exact (xs : List Word) (acc : Word) (b : Fin 32) :
    accumulate xs acc b = reduce (xs.map (fun w => w b)) (acc b) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x _xs ih => exact ih (fun c => Bool.xor (acc c) (x c))

-- None models the -1 padding sentinel after safe-load masking.
def readWord {n : Nat} (source : Fin n → Word) : Option (Fin n) → Word
  | none => fun _ => false
  | some j => source j

theorem sparse_row_correct {n : Nat} (source : Fin n → Word)
    (indices : List (Option (Fin n))) (b : Fin 32) :
    encode (accumulate (indices.map (readWord source)) (fun _ => false) b) =
      (indices.map (fun j => encode (readWord source j b))).sum := by
  rw [bitplane_exact, reduce_correct]
  simp [encode, List.map_map, Function.comp_def]

theorem padding_row_unchanged {n : Nat} (source : Fin n → Word)
    (indices : List (Option (Fin n))) (acc : Word) :
    accumulate ((none :: indices).map (readWord source)) acc =
      accumulate (indices.map (readWord source)) acc := by
  simp only [List.map_cons, accumulate, readWord]
  have h : (fun b => Bool.xor (acc b) false) = acc := by
    funext b
    cases acc b <;> rfl
  rw [h]

-- Changing the partition of the edge list preserves accumulation.
theorem packed_partition_exact (xs ys : List Word) (acc : Word) :
    accumulate (xs ++ ys) acc = accumulate ys (accumulate xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x _xs ih => exact ih (fun b => Bool.xor (acc b) (x b))

#print axioms encode_xor
#print axioms reduce_correct
#print axioms reduce_append
#print axioms padding_false
#print axioms duplicate_cancels
#print axioms bitplane_exact
#print axioms sparse_row_correct
#print axioms padding_row_unchanged
#print axioms packed_partition_exact
end Exact
