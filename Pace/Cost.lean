/-
Copyright (c) 2026 The Billy Company.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Group.Pi.Basic

/-! A vector of abstract operation counts. These units are not nanoseconds or CPU instructions. -/

@[expose] public section

namespace Pace

/-- The operations charged by the restricted checked-u32 language. -/
inductive Operation where
  | literal | read | comparison | addition | multiplication | branch | binding | returnValue
  deriving DecidableEq, Repr, Inhabited

/-- Each coordinate counts one kind of abstract operation. -/
abbrev Cost := Operation → Nat

namespace Cost

/-- One occurrence of an operation. -/
def unit (op : Operation) : Cost := fun query => if query = op then 1 else 0

/-- Number of charged operations, treating every coordinate as having unit weight. -/
def total (cost : Cost) : Nat :=
  cost .literal + cost .read + cost .comparison + cost .addition +
    cost .multiplication + cost .branch + cost .binding + cost .returnValue

/-- Price a count vector using explicit natural-number weights supplied by a model. -/
def weighted (weights cost : Cost) : Nat := total fun op => weights op * cost op

@[simp] theorem unit_self (op : Operation) : unit op op = 1 := by simp [unit]

@[simp] theorem total_zero : total 0 = 0 := rfl

@[simp] theorem total_add (a b : Cost) : total (a + b) = total a + total b := by
  simp only [total, Pi.add_apply]
  omega

@[simp] theorem total_unit (op : Operation) : total (unit op) = 1 := by
  cases op <;> decide

@[simp] theorem weighted_zero (weights : Cost) : weighted weights 0 = 0 := by
  simp [weighted, total]

@[simp] theorem weighted_add (weights a b : Cost) :
    weighted weights (a + b) = weighted weights a + weighted weights b := by
  simp only [weighted, total, Pi.add_apply, Nat.mul_add]
  omega

@[simp] theorem weighted_unit (weights : Cost) (op : Operation) :
    weighted weights (unit op) = weights op := by
  cases op <;> simp [weighted, total, unit]

end Cost

/-- CSLib's existing time monad, instantiated with operation-count vectors. -/
abbrev Counted (α : Type) := Cslib.Algorithms.Lean.TimeM Cost α

/-- Charge one operation without changing a computation's value. -/
def charge (op : Operation) : Counted PUnit :=
  Cslib.Algorithms.Lean.TimeM.tick (Cost.unit op)

@[simp] theorem charge_time (op : Operation) : (charge op).time = Cost.unit op := rfl

@[simp] theorem charge_ret (op : Operation) : (charge op).ret = PUnit.unit := rfl

end Pace
