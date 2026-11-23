/-
Copyright (c) 2026 The Billy Company.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Pace.Pilots.Sunstone.Model
public import Pace.Adapters.Aeneas
public import Pace.Pilots.Sunstone.Extracted.Funs

/-! A checked result-and-resource contract connecting both generated interpretations. -/

@[expose] public section

namespace Pace.Pilots.Sunstone

open Aeneas Aeneas.Std Result

@[step] theorem extracted_overflow_spec :
    sunstone_cost_pilot.charref.OVERFLOW ⦃ r => r.val = 1114112 ⦄ := by
  unfold sunstone_cost_pilot.charref.OVERFLOW
  simp only [sunstone_cost_pilot.charref.SCALAR_MAX]
  step*

@[step] theorem extracted_spec (number radix digit : U32) :
    sunstone_cost_pilot.charref.accumulate number radix digit
      ⦃ r => r.val = expected number.val radix.val digit.val ⦄ := by
  unfold sunstone_cost_pilot.charref.accumulate
  step as ⟨limit, hlimit⟩
  split_ifs with hnumber hradix hdigit
  · simp_all [expected, WP.spec_ok]
  · simp_all [expected, WP.spec_ok]
  · simp_all [expected, WP.spec_ok]
  · have hproduct : number.val * radix.val ≤ 1114112 * 16 :=
      Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
    have hn : number.val < 1114112 := by scalar_tac
    have hr : radix.val ≤ 16 := by scalar_tac
    have hd : digit.val < 16 := by scalar_tac
    simp only [expected, Nat.not_le_of_lt hn, Nat.not_lt_of_ge hr,
      Nat.not_le_of_lt hd, ite_false]
    step* <;> split_ifs <;> scalar_tac

/-- Every u32 call returns the same value as the separate Aeneas extraction and respects
the resource bounds derived from the generated cost program. This theorem counts model
operations; the Rust frontend and adapter remain explicit trust boundaries. -/
theorem certified (number radix digit : U32) :
    ∃ result : U32,
      sunstone_cost_pilot.charref.accumulate number radix digit = ok result ∧
      (program.eval [number.val, radix.val, digit.val]).ret = some result.val ∧
      (program.eval [number.val, radix.val, digit.val]).time .comparison ≤ 4 ∧
      (program.eval [number.val, radix.val, digit.val]).time .multiplication ≤ 1 ∧
      (program.eval [number.val, radix.val, digit.val]).time .addition ≤ 1 ∧
      Cost.total (program.eval [number.val, radix.val, digit.val]).time ≤ 27 := by
  obtain ⟨result, hreturn, hvalue⟩ :=
    Adapters.Aeneas.spec_iff_exists_ok.mp (extracted_spec number radix digit)
  refine ⟨result, hreturn, ?_, comparisons_le _, multiplications_le _, additions_le _,
    total_operations_le _⟩
  have hn : number.val ≤ u32Max := by unfold u32Max; scalar_tac
  have hr : radix.val ≤ u32Max := by unfold u32Max; scalar_tac
  have hd : digit.val ≤ u32Max := by unfold u32Max; scalar_tac
  simpa only [hvalue] using model_value number.val radix.val digit.val hn hr hd

end Pace.Pilots.Sunstone
