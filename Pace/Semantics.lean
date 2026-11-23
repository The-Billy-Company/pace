/-
Copyright (c) 2026 The Billy Company.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Pace.Cost

/-!
A small deep embedding with counted semantics. The syntax admits no arbitrary Lean function.
Costs count visited language nodes, including nodes that fail. They do not charge the Lean
interpreter's bookkeeping, heap allocation, or the compiler/runtime implementing this model.
Every arithmetic value is checked against the u32 range. Failure propagates left to right.
-/

@[expose] public section

namespace Pace

/-- Lexical variables are de Bruijn indices: index zero is the most recent binding. -/
abbrev Env := List Nat

/-- Largest supported checked-u32 value. -/
def u32Max : Nat := 4294967295

/-- Validate a mathematical natural number as a checked-u32 value. -/
def checkedU32 (n : Nat) : Option Nat := if n ≤ u32Max then some n else none

/-- Expressions in the supported, closed cost model. -/
inductive Expr where
  | lit (value : Nat)
  | var (index : Nat)
  | add (left right : Expr)
  | mul (left right : Expr)
  deriving Repr, DecidableEq

/-- Tests evaluate left to right; `or` short-circuits. -/
inductive Test where
  | ge (left right : Expr)
  | gt (left right : Expr)
  | or (left right : Test)
  deriving Repr, DecidableEq

/-- Straight-line statements with lexical bindings and conditional control flow. -/
inductive Stmt where
  | ret (value : Expr)
  | letE (value : Expr) (body : Stmt)
  | ite (condition : Test) (yes no : Stmt)
  deriving Repr, DecidableEq

/-- Execute a checked-u32 expression and charge every entered expression node. -/
def Expr.eval (expr : Expr) (env : Env) : Counted (Option Nat) :=
  match expr with
  | .lit n => do
      charge .literal
      return checkedU32 n
  | .var index => do
      charge .read
      return (env[index]?).bind checkedU32
  | .add left right => do
      charge .addition
      match ← left.eval env with
      | none => return none
      | some x =>
          match ← right.eval env with
          | none => return none
          | some y => return checkedU32 (x + y)
  | .mul left right => do
      charge .multiplication
      match ← left.eval env with
      | none => return none
      | some x =>
          match ← right.eval env with
          | none => return none
          | some y => return checkedU32 (x * y)

/-- Execute a test, charging comparisons and each short-circuit control decision. -/
def Test.eval (test : Test) (env : Env) : Counted (Option Bool) :=
  match test with
  | .ge left right => do
      charge .comparison
      match ← left.eval env with
      | none => return none
      | some x =>
          match ← right.eval env with
          | none => return none
          | some y => return some (decide (y ≤ x))
  | .gt left right => do
      charge .comparison
      match ← left.eval env with
      | none => return none
      | some x =>
          match ← right.eval env with
          | none => return none
          | some y => return some (decide (y < x))
  | .or left right => do
      charge .branch
      match ← left.eval env with
      | none => return none
      | some true => return some true
      | some false => right.eval env

/-- Execute a statement, charging binding/return/branch nodes and the chosen subtree. -/
def Stmt.eval (stmt : Stmt) (env : Env) : Counted (Option Nat) :=
  match stmt with
  | .ret value => do
      charge .returnValue
      value.eval env
  | .letE value body => do
      charge .binding
      match ← value.eval env with
      | none => return none
      | some n => body.eval (n :: env)
  | .ite condition yes no => do
      charge .branch
      match ← condition.eval env with
      | none => return none
      | some true => yes.eval env
      | some false => no.eval env

@[simp] theorem checkedU32_of_le {n : Nat} (h : n ≤ u32Max) :
    checkedU32 n = some n := by simp [checkedU32, h]

@[simp] theorem checkedU32_of_gt {n : Nat} (h : u32Max < n) :
    checkedU32 n = none := by simp [checkedU32, Nat.not_le_of_gt h]

@[simp] theorem Expr.eval_lit_ret (n : Nat) (env : Env) :
    (Expr.eval (.lit n) env).ret = checkedU32 n := rfl

@[simp] theorem Expr.eval_lit_time (n : Nat) (env : Env) :
    (Expr.eval (.lit n) env).time = Cost.unit .literal := rfl

@[simp] theorem Expr.eval_var_ret (index : Nat) (env : Env) :
    (Expr.eval (.var index) env).ret = (env[index]?).bind checkedU32 := rfl

@[simp] theorem Expr.eval_var_time (index : Nat) (env : Env) :
    (Expr.eval (.var index) env).time = Cost.unit .read := rfl

@[simp] theorem Stmt.eval_ret_ret (value : Expr) (env : Env) :
    (Stmt.eval (.ret value) env).ret = (value.eval env).ret := rfl

@[simp] theorem Stmt.eval_ret_time (value : Expr) (env : Env) :
    (Stmt.eval (.ret value) env).time = Cost.unit .returnValue + (value.eval env).time := rfl

end Pace
