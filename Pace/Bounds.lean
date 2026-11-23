/-
Copyright (c) 2026 The Billy Company.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Pace.Semantics

/-! Structural bounds hold for every environment, including failing executions. -/

@[expose] public section

namespace Pace

/-- A structural upper bound on expression counts. Early failure may use less. -/
def Expr.bound : Expr → Cost
  | .lit _ => Cost.unit .literal
  | .var _ => Cost.unit .read
  | .add left right => Cost.unit .addition + left.bound + right.bound
  | .mul left right => Cost.unit .multiplication + left.bound + right.bound

/-- A structural upper bound on test counts. The second disjunct may be skipped. -/
def Test.bound : Test → Cost
  | .ge left right | .gt left right => Cost.unit .comparison + left.bound + right.bound
  | .or left right => Cost.unit .branch + left.bound + right.bound

/-- A structural upper bound, taking the larger count in each branch coordinate. -/
def Stmt.bound : Stmt → Cost
  | .ret value => Cost.unit .returnValue + value.bound
  | .letE value body => Cost.unit .binding + value.bound + body.bound
  | .ite condition yes no =>
      Cost.unit .branch + condition.bound + fun op => max (yes.bound op) (no.bound op)

theorem Expr.eval_time_le_bound (expr : Expr) (env : Env) (op : Operation) :
    (expr.eval env).time op ≤ expr.bound op := by
  induction expr with
  | lit n => simp [Expr.bound]
  | var index => simp [Expr.bound]
  | add left right ihLeft ihRight | mul left right ihLeft ihRight =>
      simp only [Expr.eval, Cslib.Algorithms.Lean.TimeM.time_bind,
        charge_time, Expr.bound, Pi.add_apply]
      cases hLeft : (left.eval env).ret with
      | none =>
          simp only [Cslib.Algorithms.Lean.TimeM.time_pure, Pi.zero_apply, Nat.add_zero]
          omega
      | some x =>
          simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Pi.add_apply]
          cases hRight : (right.eval env).ret with
          | none | some y =>
              simp only [Cslib.Algorithms.Lean.TimeM.time_pure, Pi.zero_apply, Nat.add_zero]
              omega

theorem Test.eval_time_le_bound (test : Test) (env : Env) (op : Operation) :
    (test.eval env).time op ≤ test.bound op := by
  induction test with
  | ge left right | gt left right =>
      have ihLeft := left.eval_time_le_bound env op
      have ihRight := right.eval_time_le_bound env op
      simp only [Test.eval, Cslib.Algorithms.Lean.TimeM.time_bind,
        charge_time, Test.bound, Pi.add_apply]
      cases hLeft : (left.eval env).ret with
      | none =>
          simp only [Cslib.Algorithms.Lean.TimeM.time_pure, Pi.zero_apply, Nat.add_zero]
          omega
      | some x =>
          simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Pi.add_apply]
          cases hRight : (right.eval env).ret with
          | none | some y =>
              simp only [Cslib.Algorithms.Lean.TimeM.time_pure, Pi.zero_apply, Nat.add_zero]
              omega
  | or left right ihLeft ihRight =>
      simp only [Test.eval, Cslib.Algorithms.Lean.TimeM.time_bind,
        charge_time, Test.bound, Pi.add_apply]
      cases hLeft : (left.eval env).ret with
      | none =>
          simp only [Cslib.Algorithms.Lean.TimeM.time_pure, Pi.zero_apply, Nat.add_zero]
          omega
      | some b =>
          cases b <;>
            simp only [Cslib.Algorithms.Lean.TimeM.time_pure, Pi.zero_apply, Nat.add_zero]
          all_goals omega

theorem Stmt.eval_time_le_bound (stmt : Stmt) (env : Env) (op : Operation) :
    (stmt.eval env).time op ≤ stmt.bound op := by
  induction stmt generalizing env with
  | ret value =>
      simpa [Stmt.bound, Pi.add_apply] using
        Nat.add_le_add_left (value.eval_time_le_bound env op) (Cost.unit .returnValue op)
  | letE value body ihBody =>
      have ihValue := value.eval_time_le_bound env op
      simp only [Stmt.eval, Cslib.Algorithms.Lean.TimeM.time_bind,
        charge_time, Stmt.bound, Pi.add_apply]
      cases hValue : (value.eval env).ret with
      | none =>
          simp only [Cslib.Algorithms.Lean.TimeM.time_pure, Pi.zero_apply, Nat.add_zero]
          omega
      | some n =>
          have hBody := ihBody (n :: env)
          dsimp only
          omega
  | ite condition yes no ihYes ihNo =>
      have ihCondition := condition.eval_time_le_bound env op
      have hYes := ihYes env
      have hNo := ihNo env
      have hMaxYes := Nat.le_max_left (yes.bound op) (no.bound op)
      have hMaxNo := Nat.le_max_right (yes.bound op) (no.bound op)
      simp only [Stmt.eval, Cslib.Algorithms.Lean.TimeM.time_bind,
        charge_time, Stmt.bound, Pi.add_apply]
      cases hCondition : (condition.eval env).ret with
      | none =>
          simp only [Cslib.Algorithms.Lean.TimeM.time_pure, Pi.zero_apply, Nat.add_zero]
          omega
      | some b =>
          cases b <;> dsimp only
          all_goals omega

end Pace
