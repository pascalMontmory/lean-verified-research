-- SPDX-License-Identifier: Apache-2.0
import Mathlib

/- Pending CI: exact sparse reconstruction on a chain of overlapping triangles.
   The scope is a path of ternary colours, not the complete Halving theorem. -/
namespace PNPDefectChain

abbrev Color := Fin 3

def nextColor (a b : Color) : Color :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

def equalCost (a b : Color) : Nat := if a = b then 1 else 0

def stepCost (a b c : Color) : Nat := if c = nextColor a b then 0 else 1

theorem step_bound (a b c : Color) :
    stepCost a b c ≤ equalCost a b + equalCost a c + equalCost b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

def defectCount (a b : Color) : List Color → Nat
  | [] => equalCost a b
  | c :: cs => equalCost a b + equalCost a c + defectCount b c cs

def exceptionCount (a b : Color) : List Color → Nat
  | [] => 0
  | c :: cs => stepCost a b c + exceptionCount b c cs

theorem exception_bound_strong (a b : Color) (cs : List Color) :
    exceptionCount a b cs + equalCost a b ≤ 2 * defectCount a b cs := by
  induction cs generalizing a b with
  | nil =>
    simp only [exceptionCount, defectCount, zero_add]
    omega
  | cons c cs ih =>
    have ht := ih b c
    have hs := step_bound a b c
    simp only [exceptionCount, defectCount]
    omega

theorem exception_bound (a b : Color) (cs : List Color) :
    exceptionCount a b cs ≤ 2 * defectCount a b cs := by
  have h := exception_bound_strong a b cs
  omega

def encodeStep (a b c : Color) : Option Color :=
  if c = nextColor a b then none else some c

def decodeStep (a b : Color) (v : Option Color) : Color :=
  match v with
  | none => nextColor a b
  | some c => c

theorem decodeStep_encodeStep (a b c : Color) :
    decodeStep a b (encodeStep a b c) = c := by
  by_cases h : c = nextColor a b
  · simp [encodeStep, decodeStep, h]
  · simp [encodeStep, decodeStep, h]

def encode (a b : Color) : List Color → List (Option Color)
  | [] => []
  | c :: cs => encodeStep a b c :: encode b c cs

def decode (a b : Color) : List (Option Color) → List Color
  | [] => []
  | v :: vs => decodeStep a b v :: decode b (decodeStep a b v) vs

def markCount : List (Option Color) → Nat
  | [] => 0
  | none :: vs => markCount vs
  | some _ :: vs => 1 + markCount vs

theorem decode_encode (a b : Color) (cs : List Color) :
    decode a b (encode a b cs) = cs := by
  induction cs generalizing a b with
  | nil => rfl
  | cons c cs ih =>
    simp only [encode, decode, decodeStep_encodeStep, ih]

theorem markCount_encode (a b : Color) (cs : List Color) :
    markCount (encode a b cs) = exceptionCount a b cs := by
  induction cs generalizing a b with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c = nextColor a b <;>
      simp [encode, encodeStep, markCount, exceptionCount, stepCost, h, ih]

theorem sparse_reconstruction (a b : Color) (cs : List Color) (precision : Nat)
    (h : defectCount a b cs < precision) :
    decode a b (encode a b cs) = cs ∧
    markCount (encode a b cs) ≤ 2 * (precision - 1) := by
  refine ⟨decode_encode a b cs, ?_⟩
  rw [markCount_encode]
  have h' := exception_bound a b cs
  omega

end PNPDefectChain

#print axioms PNPDefectChain.step_bound
#print axioms PNPDefectChain.exception_bound_strong
#print axioms PNPDefectChain.exception_bound
#print axioms PNPDefectChain.decodeStep_encodeStep
#print axioms PNPDefectChain.decode_encode
#print axioms PNPDefectChain.markCount_encode
#print axioms PNPDefectChain.sparse_reconstruction
