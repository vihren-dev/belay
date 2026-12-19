import Lean
import Belay.Sqlite.ProofCost.Report
import Belay.Sqlite.Syntax.SourceRecord

set_option doc.verso true

/-! The command line of {lit}`lake exe belay-sql-check` (ADR 0017, S7). The tool has two modes. Without
{lit}`--costs` it checks the SQL files that the libraries read. With {lit}`--costs` it reports proof
costs and, with a baseline, compares them. One invocation has one mode. -/

namespace Belay.Sqlite

/-- The settings of the {lit}`--costs` mode. -/
structure CostSettings where
  /-- Print the report as JSON, which is also the baseline file. -/
  json : Bool := false
  /-- The baseline file to compare with. -/
  baseline : Option String := none
  /-- The allowance of growth in internal heartbeats. -/
  allowance : Option Nat := none

/-- What one invocation of the tool does. -/
inductive CheckCommand where
  /-- Compare the SQL files that the libraries read with the files on disk. -/
  | sqlFiles (library : Option String)
  /-- Report proof costs of the libraries, or compare them with a baseline. -/
  | costs (library : Option String) (settings : CostSettings)

/-- The usage text, which an argument error repeats. -/
def usage : String :=
  "usage: lake exe belay-sql-check [--library NAME]\n" ++
  "       lake exe belay-sql-check --costs [--library NAME] [--json | --baseline FILE --allowance UNITS]"

/-- Read the arguments, or say what to change. -/
def parseArguments (arguments : List String) : Except String CheckCommand := do
  let costs := arguments.contains "--costs"
  let rec go (rest : List String) (library : Option String) (settings : CostSettings) :
      Except String (Option String × CostSettings) :=
    match rest with
    | [] => .ok (library, settings)
    | "--costs" :: more => go more library settings
    | "--library" :: name :: more => go more (some name) settings
    | "--json" :: more => go more library { settings with json := true }
    | "--baseline" :: file :: more => go more library { settings with baseline := some file }
    | "--allowance" :: units :: more => do
      go more library { settings with allowance := some (← parseUnits units) }
    | other :: _ => .error s!"unexpected argument {other}\n{usage}"
  let (library, settings) ← go arguments none {}
  if !costs then
    if settings.json || settings.baseline.isSome || settings.allowance.isSome then
      throw s!"--json, --baseline and --allowance work only with --costs\n{usage}"
    return .sqlFiles library
  if settings.baseline.isSome && settings.allowance.isNone then
    throw "--baseline needs --allowance UNITS; write the growth in Lean budget units that a proof may have, for example 0 or 2.5"
  if settings.allowance.isSome && settings.baseline.isNone then
    throw "--allowance needs --baseline FILE; the allowance is the growth that a comparison accepts"
  if settings.json && settings.baseline.isSome then
    throw "--json prints the report that serves as a baseline, so it cannot be combined with --baseline; run the two modes separately"
  return .costs library settings

/-! Reading proof costs from a compiled module (ADR 0017, S7). The checker reads the module file
and runs no elaboration. It takes the stored records, the theorems that the author wrote, and a
comparison of the module's Lean file with the text that the collector hashed. This module needs no
Lake: the checker gives it the paths. -/

open Lean System

/-- The records of one module's entry array, as the elaborator stored them. -/
private unsafe def decodeRecordsUnsafe (entries : Array EnvExtensionEntry) : Array ProofCostRecord :=
  unsafeCast entries

/-- Read the stored records. Only the extension {lean}`proofCostExtensionName` stores values of this type. -/
@[implemented_by decodeRecordsUnsafe]
private opaque decodeRecords (entries : Array EnvExtensionEntry) : Array ProofCostRecord

/-- The declaration ranges of one module's entry array, as Lean stored them. -/
private unsafe def decodeRangesUnsafe (entries : Array EnvExtensionEntry) : Array (Name × DeclarationRanges) :=
  unsafeCast entries

/-- Read the stored ranges. Only {lit}`Lean.declRangeExt` stores values of this type. -/
@[implemented_by decodeRangesUnsafe]
private opaque decodeRanges (entries : Array EnvExtensionEntry) : Array (Name × DeclarationRanges)

/-- Whether one source range contains another, and they are not the same range. -/
private def encloses (outer inner : DeclarationRange) : Bool :=
  let before (first second : Position) := first.line < second.line || (first.line == second.line && first.column ≤ second.column)
  before outer.pos inner.pos && before inner.endPos outer.endPos &&
    (outer.pos != inner.pos || outer.endPos != inner.endPos)

/-- The names of the declarations that no other declaration of the module encloses. A theorem in a
{lit}`where` or {lit}`let rec` clause is inside the range of its parent, and belongs to its record. -/
private def outermost (ranges : Array (Name × DeclarationRanges)) : NameSet :=
  ranges.foldl (fun kept (name, own) =>
    if ranges.any fun (other, outer) => other != name && encloses outer.range own.range then kept
    else kept.insert name) {}

/-- The theorems that the author wrote: a theorem with a declaration range that no other range
encloses. Lean stores no range for the equation lemmas, size lemmas and other theorems that it
generates. -/
private def writtenTheorems (data : ModuleData) : Array String :=
  let ranges := match data.entries.find? (·.1 == `Lean.declRangeExt) with
    | some (_, entries) => decodeRanges entries
    | none => #[]
  let written := outermost ranges
  (data.constNames.zip data.constants).filterMap fun (name, info) =>
    match info with
    | .thmInfo _ => if written.contains name then some name.toString else none
    | .axiomInfo _ | .defnInfo _ | .opaqueInfo _ | .quotInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => none

/-- Read the compiled module {lit}`olean`. The Lean file {lit}`source` is the file that the module
was compiled from; it tells whether the records are stale. For a module file, read the private
part with its preceding parts to get the authored theorem bodies and their source ranges. A module without records cannot be stale. -/
def readModuleCosts (module : String) (olean source : FilePath) : IO ModuleCosts := do
  let (header, _) ← readModuleData olean
  let data ← if header.isModule then do
    let parts ← readModuleDataParts #[olean, OLeanLevel.server.adjustFileName olean,
      OLeanLevel.private.adjustFileName olean]
    let some (data, _) := parts.back?
      | throw <| IO.userError s!"Missing compiled data for {module} at {olean}. Rebuild the library."
    pure data
  else pure header
  let records := match data.entries.find? (·.1 == proofCostExtensionName) with
    | some (_, entries) => decodeRecords entries
    | none => #[]
  let stale ← if records.isEmpty then pure false else
    if ← source.pathExists then
      let current := sqlTextHash (← IO.FS.readFile source)
      pure (records.any (·.sourceHash != current))
    else pure true
  return { module, records, theorems := writtenTheorems data, stale }

/-! The {lit}`--costs` mode of {lit}`lake exe belay-sql-check` (ADR 0017, S7). The checker lists the
modules of each selected library with their compiled and source files; this module reads them and
prints the report or the comparison. It never builds, and it never writes a file, so the baseline
stays as the user saved it. -/

/-- A module of a selected library with the files that the checker needs. -/
structure ModuleFiles where
  /-- The module name. -/
  name : String
  /-- The compiled file. -/
  olean : FilePath
  /-- The Lean file that the module is compiled from. -/
  source : FilePath

/-- Read the costs of one library. A module that cannot be read is a problem, because the library then
has no evidence about it. -/
def libraryCosts (name : String) (modules : Array ModuleFiles) : IO (LibraryCosts × Array String) := do
  let mut read : Array ModuleCosts := #[]
  let mut problems : Array String := #[]
  for module in modules do
    if !(← module.olean.pathExists) then
      problems := problems.push s!"library {name}: module {module.name} has no compiled file {module.olean}; run lake build {name} to compile it"
      continue
    try read := read.push (← readModuleCosts module.name module.olean module.source)
    catch error =>
      problems := problems.push s!"library {name}: cannot read the compiled module {module.name}: {error}; delete its files in the build folder and run lake build {name}"
  let costs := LibraryCosts.ofModules name read
  let stale := costs.stale.map fun module =>
    s!"library {name}: module {module} changed after it was compiled, so its counts may not describe the file; run lake build {name} and check again"
  return (costs, problems ++ stale)

/-- Read a baseline file, or say what to change. -/
def readBaseline (file : String) : IO (Except String (Array LibraryCosts)) := do
  let advice := s!"; create it with lake exe belay-sql-check --costs --json > {file}"
  unless ← (FilePath.mk file).pathExists do return .error s!"the baseline {file} does not exist{advice}"
  let text ← try IO.FS.readFile file catch error =>
    return .error s!"the baseline {file} cannot be read: {error}{advice}"
  match Json.parse text with
  | .error message => return .error s!"the baseline {file} is not JSON: {message}{advice}"
  | .ok json => return (costsOfJson json).mapError fun message => s!"the baseline {file} has an unexpected shape: {message}{advice}"

/-- Print the costs or the comparison for the selected libraries. The result is the exit code: 0 for a
report or a comparison without findings, 1 for growth or for a proof without a completed count, and
2 for incompatible records, a baseline that cannot be used, and libraries that cannot be read. -/
def runCosts (libraries : Array (String × Array ModuleFiles)) (settings : CostSettings) : IO UInt32 := do
  let mut costs : Array LibraryCosts := #[]
  let mut problems : Array String := #[]
  for (name, modules) in libraries do
    let (found, trouble) ← libraryCosts name modules
    costs := costs.push found
    problems := problems ++ trouble
  let mut code : UInt32 := 0
  match settings.baseline, settings.allowance with
  | some file, some allowance =>
    match ← readBaseline file with
    | .error message => problems := problems.push message
    | .ok baseline =>
      let comparisons := compareCosts allowance baseline costs
      for comparison in comparisons do IO.println (comparison.render allowance)
      code := comparisonExit comparisons
  | _, _ => IO.println (if settings.json then (costsJson costs).pretty else renderCosts costs)
  for problem in problems do IO.eprintln s!"error: {problem}"
  return if problems.isEmpty then code else 2

end Belay.Sqlite
