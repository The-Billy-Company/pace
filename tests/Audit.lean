/-
Copyright (c) 2026 The Billy Company.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Pace
import Tooling.AuditSupport
meta import Tooling.AuditSupport

-- Run the shared audit during elaboration, without native linking.
run_cmd do
  let result ← unsafe PaceAudit.loadAndCheck (← Lean.getEnv).header.moduleNames
  match result with
  | .error message => throwError "{message}"
  | .ok report => Lean.logInfo report.message
