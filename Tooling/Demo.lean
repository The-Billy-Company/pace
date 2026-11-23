/-
Copyright (c) 2026 The Billy Company.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Pace
meta import Pace

public section

def main : IO Unit := do
  let samples : List (Nat × Nat × Nat) :=
    [(1114112, 10, 9), (0, 17, 0), (0, 10, 16), (42, 16, 3), (1114111, 16, 15)]
  for (number, radix, digit) in samples do
    let result := Pace.Pilots.Sunstone.program.eval [number, radix, digit]
    IO.println s!"({number}, {radix}, {digit}) => {repr result.ret}; comparisons={result.time .comparison}, mul={result.time .multiplication}, add={result.time .addition}, total={Pace.Cost.total result.time}"
