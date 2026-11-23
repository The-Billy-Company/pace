/-
Copyright (c) 2026 The Billy Company.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Aeneas

/-! Aeneas result contracts expose successful returned values without assuming termination. -/

public section

namespace Pace.Adapters.Aeneas

/-- A successful Aeneas contract supplies a returned value; panic and divergence cannot satisfy it. -/
theorem spec_iff_exists_ok {α : Type} {computation : _root_.Aeneas.Std.Result α}
    {post : α → Prop} :
    _root_.Aeneas.Std.WP.spec computation post ↔
      ∃ result, computation = _root_.Aeneas.Std.Result.ok result ∧ post result := by
  constructor
  · intro h
    cases computation with
    | ret result => exact ⟨result, rfl, by simpa using h⟩
    | vis event continuation => simp at h
    | div => simp at h
  · rintro ⟨result, rfl, h⟩
    simpa using h

end Pace.Adapters.Aeneas
