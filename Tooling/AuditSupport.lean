/-
Copyright (c) 2026 The Billy Company.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean

public section

namespace PaceAudit

open Lean

private instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

/-- Counts from a successful audit of the declarations in imported Pace modules. -/
structure Report where
  declarations : Nat
  theorems : Nat
  deriving Repr

/-- Human-readable result shared by the compile-time and runtime audit entry points. -/
def Report.message (report : Report) : String :=
  s!"Pace audit passed: {report.declarations} declarations, {report.theorems} theorems; no project postulates, sorry or native-evaluation axioms"

/--
Check every loaded declaration originating in a Pace module, including generated names.
Reject project postulates and transitive dependencies on any nonstandard axiom, in definitions
as well as theorems. This inspects the supplied environment; the runtime entry point separately
imports Pace with kernel trust level zero.
-/
def check (env : Environment) : Except String Report := do
  let declarations := env.toKernelEnv.constants.fold (init := #[]) fun entries name info =>
    match env.getModuleIdxFor? name >>= (env.header.moduleNames[·.toNat]?) with
    | some moduleName =>
        if (`Pace).isPrefixOf moduleName then entries.push (name, info) else entries
    | none => entries
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut theorems := 0
  for (name, info) in declarations do
    let axioms := ((collectAxioms name : StateM Environment (Array Name)).run env).1
    -- The module system exports theorem signatures as axiom-shaped stubs. The official
    -- dependency collector recovers their original dependencies from exportedAxiomsExt.
    -- A real postulate lists itself; an exported theorem stub does not.
    if axioms.contains name then
      throw s!"Project postulate is forbidden: {name}"
    if (info matches .thmInfo _) || (info matches .axiomInfo _) then
      theorems := theorems + 1
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throw s!"{name} depends on forbidden axiom {axiomName}"
  unless theorems > 0 do
    throw "No Pace theorems found"
  return ⟨declarations.size, theorems⟩

/--
Reload the complete private data of every owned module before checking it. Public imports can
hide unused private postulates, so checking only the elaborator's current public environment
would miss them. External modules keep their public data and official axiom-dependency metadata.
The import environment is retained for the lifetime of this short-lived audit process because
loaded environment extensions can retain references to it.
-/
unsafe def loadAndCheck (moduleNames : Array Name) : IO (Except String Report) := do
  enableInitializersExecution
  let owned := moduleNames.filter fun name => (`Pace).isPrefixOf name
  let imports := owned.map fun name => ({ module := name, importAll := true } : Import)
  let env ← importModules imports {} (trustLevel := 0) (leakEnv := true)
    (loadExts := true) (level := .exported)
  return check env

end PaceAudit
