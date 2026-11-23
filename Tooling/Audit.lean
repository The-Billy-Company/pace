/-
Copyright (c) 2026 The Billy Company.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Tooling.AuditSupport
meta import Tooling.AuditSupport
import Pace

public section

open Lean

/-- Audit all declarations owned by imported Pace modules, including generated code. -/
unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let rootEnv ← importModules #[{ module := `Pace }] {} (trustLevel := 0)
    (leakEnv := true) (loadExts := true) (level := .exported)
  match ← PaceAudit.loadAndCheck rootEnv.header.moduleNames with
  | .error message => throw <| IO.userError message
  | .ok report =>
      IO.println report.message
      return 0
