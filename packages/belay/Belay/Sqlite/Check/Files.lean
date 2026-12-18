import Belay.Sqlite.Program.Database
import Belay.Sqlite.Program.FileScripts

set_option doc.verso true

namespace Belay.Sqlite

open Lean Elab Term

/-- The errors of the chosen statements against the catalog of the database, as {lit}`sql!` gives
them: each at the Lean form, with the SQL position. Statements resolve in order from the
database's catalog, so earlier schema changes of the script are visible to later ones. -/
def LoadedSqlFile.logResolution (file : LoadedSqlFile) (reference : Syntax) (database : Database)
    (chosen : Array Translation.ParameterizedStatement) (entry : Option String := none) : TermElabM Unit :=
  for diagnostic in scriptDiagnostics database.raw.connection.resolveState file.source.text.toUTF8
      (chosen.toList.map (·.statement)) do
    logErrorAt reference (file.source.diagnostic diagnostic entry)

open Lean Elab Command Term

/-- Define one entry of the module as the script of its statement, with its documentation and
declaration range. Errors of the entry are logged, so the other entries are still defined. -/
def defineEntry (stx : Syntax) (file : LoadedSqlFile) (database : Option Database) (declName : Name)
    (entry : NamedEntry) : TermElabM Unit := do
  let (start, stop) := file.layout.statements[entry.statement]!
  let selection : FileSelection := { statements := #[entry.statement], replayStart := start, replayStop := stop }
  let chosen := file.chosen selection
  if let some database := database then file.logResolution stx database chosen (some entry.name)
  let value ← instantiateMVars (← fileScriptTerm stx file.source (file.replayText selection) chosen (some entry.name))
  let type ← Meta.inferType value
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  let use ← currentSqlSourceUse file.source (some declName)
  modifyEnv (recordSqlSourceUse · use)
  addAndCompile <| .defnDecl { name := declName, levelParams := [], type := type, value := value,
                               hints := hints, safety := .safe }
  addDocStringCore declName (entryDocumentation file entry)
  addDeclarationRangesFromSyntax declName stx

/-! What {lit}`sql_file` and {lit}`sql_module` share (ADR 0017, S7): loading and translating a
file once, choosing statements from it, and checking them against a database with the errors of
{lit}`sql!`. Each error is raised at the Lean form and names the SQL file, line and column. -/

/-- Check the chosen statements against the value of the database term, once. A database with
its own error shows that error and gives no extra diagnostics here. -/
def LoadedSqlFile.checkAgainst (file : LoadedSqlFile) (reference databaseTerm : Syntax)
    (chosen : Array Translation.ParameterizedStatement) : TermElabM Unit := do
  if let some database ← evaluateDatabase databaseTerm then
    file.logResolution reference database.value chosen

/-! {lit}`sql_file "path"` (ADR 0017, S7): the script of an SQL file of the package, as
{lit}`sql` gives it for the same text. A file with goose or dbmate direction markers needs a
{lit}`(section := "up")` or {lit}`"down"`. {lit}`(against := db)` checks the statements against
the database as {lit}`sql!` does, without changing the script. -/

/-- Elaborate {lit}`sql_file`: load the file, select its statements, check them against the
database when one is given, and build the script. -/
@[term_elab sqlFileTerm]
def elabSqlFile : TermElab := fun stx _ => do
  let some path := stx[1].isStrLit? | throwUnsupportedSyntax
  let (section_, against) ← fileOptions stx[2].getArgs
  let file ← loadSqlFile stx path
  let selection ← match section_ with
    | none => match selectWholeFile file.layout with
      | .error problem => file.fail stx problem
      | .ok selection => pure selection
    | some literal =>
      let some name := literal.isStrLit? | throwUnsupportedSyntax
      match parseSection name with
      | .error problem => throwErrorAt literal (file.source.problem problem)
      | .ok direction => match selectSection file.layout direction with
        | .error problem => file.fail stx problem
        | .ok selection => pure selection
  let chosen := file.chosen selection
  if let some database := against then file.checkAgainst stx database chosen
  fileScriptTerm stx file.source (file.replayText selection) chosen

/-! {lit}`sql_module Queries from "sql/queries.sql"` (ADR 0017, S7): one definition for each
statement that a {lit}`-- name: id` marker names. Each definition is the script of its statement,
as {lit}`sql_file` would give for that statement's text, with the marker's documentation and
SQL location as its docstring. -/

/-- Elaborate {lit}`sql_module`: load and select the named entries, refuse names that already
exist before defining any, and define each entry. -/
@[command_elab sqlModuleCommand]
def elabSqlModule : CommandElab := fun stx => do
  let some path := stx[3].isStrLit? | throwUnsupportedSyntax
  let prefix_ := (← getCurrNamespace) ++ stx[1].getId
  runTermElabM fun _ => do
    let file ← loadSqlFile stx path
    let entries ← match selectNamed file.layout with
      | .error problem => file.fail stx problem
      | .ok entries => pure entries
    for entry in entries do
      if (← getEnv).contains (prefix_ ++ Name.mkSimple entry.name) then
        file.fail stx { range := some (entry.marker.start, entry.marker.stop), message :=
          s!"the name {prefix_ ++ Name.mkSimple entry.name} is already declared; rename the SQL entry, or choose another module name" } (some entry.name)
    let database ← match stx[4].getOptional? with
      | some option => pure ((← evaluateDatabase option[1][2]).map (·.value))
      | none => pure none
    for entry in entries do
      try defineEntry stx file database (prefix_ ++ Name.mkSimple entry.name) entry
      catch error => logException error

end Belay.Sqlite
