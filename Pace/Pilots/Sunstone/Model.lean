/-
Copyright (c) 2026 The Billy Company.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Pace.Bounds
public import Pace.Pilots.Sunstone.Program

/-! Numeric specification and resource bounds for the generated cost program. -/

@[expose] public section

namespace Pace.Pilots.Sunstone

/-- The numeric result specified by the Rust guards and saturation rule. -/
def expected (number radix digit : Nat) : Nat :=
  if 1114112 ≤ number then 1114112
  else if 16 < radix then 1114112
  else if 16 ≤ digit then 1114112
  else if 1114112 < number * radix + digit then 1114112
  else number * radix + digit

/-- The generated program performs at most four modeled comparisons, for every environment. -/
theorem comparisons_le (env : Env) : (program.eval env).time .comparison ≤ 4 := by
  simpa [program, Stmt.bound, Test.bound, Expr.bound, Cost.unit] using
    Stmt.eval_time_le_bound program env .comparison

/-- The generated program attempts at most one checked multiplication. -/
theorem multiplications_le (env : Env) : (program.eval env).time .multiplication ≤ 1 := by
  simpa [program, Stmt.bound, Test.bound, Expr.bound, Cost.unit] using
    Stmt.eval_time_le_bound program env .multiplication

/-- The generated program attempts at most one checked addition. Constant folding is free. -/
theorem additions_le (env : Env) : (program.eval env).time .addition ≤ 1 := by
  simpa [program, Stmt.bound, Test.bound, Expr.bound, Cost.unit] using
    Stmt.eval_time_le_bound program env .addition

/-- All eight resource coordinates together consume at most 27 abstract node visits. -/
theorem total_operations_le (env : Env) : Cost.total (program.eval env).time ≤ 27 := by
  have hLiteral := Stmt.eval_time_le_bound program env .literal
  have hRead := Stmt.eval_time_le_bound program env .read
  have hComparison := Stmt.eval_time_le_bound program env .comparison
  have hAddition := Stmt.eval_time_le_bound program env .addition
  have hMultiplication := Stmt.eval_time_le_bound program env .multiplication
  have hBranch := Stmt.eval_time_le_bound program env .branch
  have hBinding := Stmt.eval_time_le_bound program env .binding
  have hReturn := Stmt.eval_time_le_bound program env .returnValue
  have hTotal : Cost.total (program.eval env).time ≤ Cost.total program.bound := by
    simp only [Cost.total]
    omega
  have hStatic : Cost.total program.bound = 27 := by decide
  simpa only [hStatic] using hTotal

/-- The counted evaluator computes the Rust guard/saturation result on all u32 inputs. -/
theorem model_value (number radix digit : Nat)
    (hn : number ≤ u32Max) (hr : radix ≤ u32Max) (hd : digit ≤ u32Max) :
    (program.eval [number, radix, digit]).ret = some (expected number radix digit) := by
  simp only [u32Max] at hn hr hd
  by_cases hnumber : 1114112 ≤ number
  · simp [program, Stmt.eval, Test.eval, Expr.eval, checkedU32, u32Max,
      expected, hnumber, hn, hr, hd, charge]
  · by_cases hradix : 16 < radix
    · simp [program, Stmt.eval, Test.eval, Expr.eval, checkedU32, u32Max,
        expected, hnumber, hradix, hn, hr, hd, charge]
    · by_cases hdigit : 16 ≤ digit
      · simp [program, Stmt.eval, Test.eval, Expr.eval, checkedU32, u32Max,
          expected, hnumber, hradix, hdigit, hn, hr, hd, charge]
      · have hproduct : number * radix ≤ 1114112 * 16 :=
          Nat.mul_le_mul (by omega) (by omega)
        have hmul : number * radix ≤ u32Max := by unfold u32Max; omega
        have hadd : number * radix + digit ≤ u32Max := by unfold u32Max; omega
        simp only [u32Max] at hmul hadd
        by_cases hnext : 1114112 < number * radix + digit <;>
          simp [program, Stmt.eval, Test.eval, Expr.eval, checkedU32, u32Max,
            expected, hnumber, hradix, hdigit, hnext, hn, hr, hd, hmul, hadd, charge]

end Pace.Pilots.Sunstone
