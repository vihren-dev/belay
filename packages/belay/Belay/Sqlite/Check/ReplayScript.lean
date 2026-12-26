import Belay.Sqlite.Check.Certificates
import Belay.Sqlite.Check.ReplaySchema

set_option doc.verso true

/-! Evaluation used only to prepare replay data. Compiled evaluation is untrusted: the kernel
must confirm that the reified result is equal to the original script or database projection.
This also rejects a custom compiled implementation that disagrees with its Lean definition. -/

namespace Belay.Sqlite.Replay

open Lean Elab Term Meta

/-- Evaluate a script through Lean's compiled implementation. Only the checked wrapper
below can use the result as replay data for a supplied expression. -/
unsafe def evaluateScriptUnsafe (expression : Expr) : TermElabM Script :=
  evalExpr Script (mkConst ``Script) expression

/-- Compiled script evaluation, before equality with the original term has been checked. -/
@[implemented_by evaluateScriptUnsafe]
opaque evaluateScript (expression : Expr) : TermElabM Script

/-- Kernel-check equality of a projected value with its reified compiled result. Exclusions
are the same ones used for the original claim's certificate. -/
private def checkValue (expression projection literal : Expr) (excluded : Array Name)
    (excludedLocals : Array FVarId) : TermElabM Unit := do
  discard <| Check.certify (← mkEq (mkApp projection expression) literal)
    (← mkEqRefl literal) excluded excludedLocals

/-- Evaluate a database for replay and check its exact raw catalog, rowids and values against
the original expression. Runtime validity alone cannot establish that equality. -/
def databaseValue (expression : Expr) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : TermElabM Database := do
  Check.auditDependencies #[expression] excluded excludedLocals
  checkWithKernel (mkApp2 (mkConst ``id [Level.one]) (mkConst ``Database) expression)
  let value ← evaluateDatabaseExpr expression
  checkValue expression (mkConst ``Database.raw) (toExpr value.raw) excluded excludedLocals
  return value

/-- Evaluate a script for replay and check its exact statements and bindings against the
original expression. Source metadata cannot replace this check. -/
def scriptValue (expression : Expr) (excluded : Array Name := #[])
    (excludedLocals : Array FVarId := #[]) : TermElabM Script := do
  Check.auditDependencies #[expression] excluded excludedLocals
  checkWithKernel (mkApp2 (mkConst ``id [Level.one]) (mkConst ``Script) expression)
  let value ← evaluateScript expression
  checkValue expression (mkConst ``Script.statements) (toExpr value.statements) excluded excludedLocals
  return value

/-! Validate replay construction against the supplied witness. Both original db! text and SQL printed from the catalog must reconstruct the
same catalog, rowids and cells through the existing model runner. -/

/-- Translate text for replay, retaining statement ranges and parameter tokens. Translation
refusal is an unavailable replay, rather than an alleged native SQLite error. -/
def translated (text : String) : IO (Except String (Array Translation.ParameterizedStatement)) := do
  return (← translateText text).mapError (fun refusal => refusal.message)

/-- The INSERT statements of the rows that the database has in the table of this name. None
when the catalog has no table of the name or a row has no SQL spelling. -/
private def tableRowsSql (database : Database) (name : Model.Identifier) : Option String := do
  let some (object, position) := database.raw.catalog.zipIdx.find? (·.1.name.sameName name)
    | none
  let .table table := object.entry | none
  let rows ← (database.raw.rows.getD position []).mapM (rowSql object.name table)
  return String.join rows

/-- The construction of a database on the catalog of a schema text ({lit}`schemaRowsSql`). -/
inductive SchemaConstruction where
  /-- One text: the schema's statements, with each table's rows right after the statement that
  creates the table. -/
  | inline (text : String)
  /-- The schema's statements without their INSERTs, then the rows of every table, which the
  replay inserts with the triggers off. -/
  | triggersOff (schema rows : String)
  deriving Inhabited

/-- The replay text of a construction. For {name}`SchemaConstruction.triggersOff`, the SQLite
shell commands {lit}`.dbconfig enable_trigger off` and {lit}`on` enclose the rows, so that no
trigger fires while they are inserted. -/
def SchemaConstruction.text : SchemaConstruction → String
  | .inline text => text
  | .triggersOff schema rows =>
    schema ++ ".dbconfig enable_trigger off\n" ++ rows ++ ".dbconfig enable_trigger on\n"

/-- The construction of a database whose catalog comes from SQL text, for example a candidate
that the checker generated on the schema of a {lit}`db!` constant. The INSERT statements of the
text are left out; the database's rows replace them. When the text has only CREATE and INSERT
statements, the rows of each table follow the statement that creates the table, so they are
stored before any trigger or index that a later statement creates, and no trigger fires
({name}`SchemaConstruction.inline`). Otherwise, for example with an ALTER TABLE, the text's other
statements come first, then the rows of every table with the triggers off
({name}`SchemaConstruction.triggersOff`). None when the text has a PRAGMA, which can change the
connection that inserts the rows, or a row has no SQL spelling. For CREATE TABLE AS SELECT,
return none so the caller can print the catalog. Replaying its source query could insert
rows twice. The construction is a proposal:
both paths restore the automatic keys last. The caller validates that it builds exactly the database. -/
def schemaRowsSql (schema : String) (database : Database) : IO (Option SchemaConstruction) := do
  let .ok items ← translated schema | return none
  let bytes := schema.toUTF8
  let mut inline := some #[]
  let mut statements := #[]
  for item in items do
    let span := item.statement.span
    let some text := String.fromUTF8? (bytes.extract span.start span.stop) | return none
    match item.statement.value with
    | .insert .. | .insertSelect .. => continue
    | .pragma .. | .createTableAs .. => return none
    | .createTable name .. =>
      inline := inline.bind fun fragments => (tableRowsSql database name).map (fragments.push <| text ++ ";\n" ++ ·)
      statements := statements.push (text ++ ";\n")
    | .createIndex .. | .createView .. | .createTrigger .. =>
      inline := inline.map (·.push (text ++ ";\n"))
      statements := statements.push (text ++ ";\n")
    | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView ..
    | .dropIndex .. | .dropTrigger .. | .begin _ | .commit | .rollback | .update .. | .delete .. | .select .. =>
      inline := none
      statements := statements.push (text ++ ";\n")
  let some sequence ← sequenceSqlWith (fun _ => pure ()) database | return none
  if let some fragments := inline then return some (.inline (String.join fragments.toList ++ sequence))
  let tables := database.raw.catalog.filter fun object => (object.entry matches .table _) && object.name != Model.Catalog.sequenceName
  let some rows := tables.mapM (tableRowsSql database ·.name) | return none
  return some (.triggersOff (String.join statements.toList) (String.join rows ++ sequence))

/-- Check that construction text builds precisely the supplied database, with no parameters,
errors, model restrictions or open transaction. A different catalog or cell fails validation. -/
def validateConstruction (text : String) (database : Database) : IO (Except String Unit) := do
  let .ok items ← translated text | return .error "database construction cannot be translated"
  if items.any (fun item => !item.parameters.isEmpty) then
    return .error "database construction has unbound parameters"
  let (diagnostics, connection) := runDiagnostics text.toUTF8 (items.toList.map (·.statement))
  if !diagnostics.isEmpty then return .error "database construction has an error or unavailable observation"
  if connection.state.database != database.raw then
    return .error "database construction does not reproduce the witness"
  return .ok ()

/-- Obtain checked database data and validated construction text. An explicit text is the
flexible primitive; otherwise use original db! metadata or SQL printed from the catalog.
Unsupported reconstruction fails without replacing the witness with another database. -/
def construction (expression : Expr) (text : Option String := none)
    (excluded : Array Name := #[]) (excludedLocals : Array FVarId := #[]) :
    TermElabM (Database × String) := do
  let database ← databaseValue expression excluded excludedLocals
  let source ← sourceOf databaseSourceKey expression
  let some text := text.or (source.map (·.text)) |>.or (databaseSql database)
    | throwError "no SQL construction is available for this database; supply its construction text"
  match ← (validateConstruction text database : IO _) with
  | .error reason => throwError "{reason}; supply SQL that builds this exact database"
  | .ok () => return (database, text)

/-! Replay the original SQL with SQLite shell bindings. Construction and parameter setup
can change connection counters, so this replay path requires statements to read neither a
clock nor counters. Other environments remain usable by certification and can yield unknown
replay. Every model step comes from the existing script runner. The witness that the replay reports
identifies the model execution that it follows: a statement with more than one possible execution
({name}`Belay.Sqlite.Model.RunStep.executions`) has no replay, because the report would have to
choose one execution for SQLite to confirm. -/

open Belay.Sqlite.Model

/-- The checked script value, its original SQL, and the parameter tokens recovered by
retranslation. Source text supplies spellings only; the actual bindings come from the value. -/
structure ScriptText where
  /-- The script whose statements and bindings passed kernel equality checking. -/
  value : Script
  /-- Original SQL text, before binding; query expressions are never replaced by answers. -/
  text : String
  /-- Translated statements with the original ranges and parameter names. -/
  items : Array Translation.ParameterizedStatement

/-- Match explicit or recovered SQL with an already checked script value. This function
checks syntax and recovers ranges; the caller is responsible for the value's equality with
its original expression. An explicit text supports hand-built script terms. -/
def scriptTextOf (expression : Expr) (value : Script) (text : Option String := none) : TermElabM ScriptText := do
  let source ← sourceOf scriptSourceKey expression
  let some text := text.or (source.map (·.text))
    | throwError "no original SQL is available for this script; supply its SQL text"
  let .ok items ← (translated text : IO _)
    | throwError "the supplied SQL cannot be translated for replay"
  if items.toList.map (·.statement.value) != value.statements.map (·.1) then
    throwError "the supplied SQL does not represent this script; supply the original SQL"
  return { value, text, items }

/-- Validate explicit or recovered SQL against a script's actual statement syntax. Rebinding
is retained because the value is evaluated from the complete supplied expression. -/
def scriptText (expression : Expr) (text : Option String := none)
    (excluded : Array Name := #[]) (excludedLocals : Array FVarId := #[]) : TermElabM ScriptText := do
  scriptTextOf expression (← scriptValue expression excluded excludedLocals) text

/-- Render SQLite shell bindings without rewriting the original query. The shell's parameter
table holds typed values; numeric slots use their assigned numbers and named slots retain
their signs. Missing values bind NULL, as in the model. -/
def bindingsSql (parameters : List Translation.Parameter) (values : List Value) : Option String := do
  if parameters.isEmpty then return ""
  let entries := parameters.foldl (fun found parameter =>
    let key := parameterKey parameter
    if found.any (fun (old, _) => old == key) then found
    else found ++ [(key, values.getD (parameter.number - 1) .null)]) []
  let inserts ← entries.mapM fun (key, value) => do
    let value ← valueLiteral value
    return "INSERT INTO temp.sqlite_parameters(key,value) VALUES ('" ++ key.replace "'" "''" ++
      "'," ++ value ++ ");\n"
  return "DELETE FROM temp.sqlite_parameters;\n" ++ String.join inserts

/-- Conservatively detect access to the SQLite shell's binding table. Scanning validated
SQL and construction text also covers trigger bodies. A mention in a comment or string can
refuse replay unnecessarily; certification and explicit database replay remain available. -/
def mentionsBindingTable (text : String) : Bool :=
  (text.toLower.splitOn "sqlite_parameters").length > 1

/-- Read environment dependencies and observations through the model's ordinary step.
The shell replay supports no clock/counter reads, including reads in subqueries and triggers.
An unmodeled step returns an unavailable result, never a native SQL failure. A statement with more
than one possible execution is unavailable too, because the shell's run is one execution. -/
def observations (database : Database) (script : Script) : Except String (List Output) := do
  let mut connection := database.raw.connection
  let mut outputs := []
  for ((statement, values), index) in script.statements.zipIdx do
    let step := runScriptStepWith (fun reason => Except.error reason)
      (fun resolved after clock run transition =>
        if resolved.readsClock || !resolved.counterReads.isEmpty then
          .error "replay of clock or connection-counter reads is unavailable"
        else .ok (ranScriptStep index values connection resolved after clock run transition))
      runContext none index connection statement values
    match ← step with
    | .ended reason => throw reason
    | .continued output next others =>
      unless others.isEmpty do
        throw s!"statement {index + 1} has more than one possible execution in the model, and the replay follows only one; write a statement that has one execution, or use the checked witness without replay"
      outputs := outputs ++ [output]; connection := next
  return outputs

/-- A replay whose construction and source match the checked values. Observations describe
the model, including every permitted result of a nondeterministic query; they are not a claim
that the shell has already run. No clock or counter is read by this replay's statements. -/
structure Report where
  /-- SQL that reconstructs the exact initial database. -/
  construction : String
  /-- Original SQL of the claim, retaining parameter references. None denotes a plain Lean predicate. -/
  original : Option String := none
  /-- Actual parameter values, in slot order for each statement. -/
  bindings : List (List Value) := []
  /-- Model observations. An unavailable model observation prevents this report. -/
  outputs : List Output := []
  /-- SQLite shell text: construction, bindings and original statements. -/
  sqlite : String
  /-- What the replay does not cover, for a claim about a program that runs Lean code. None when the
  replay runs every statement of the claim. -/
  note : Option String := none
  /-- The name of the claim's script, for example {lit}`uniqueEmail`, to label its outputs.
  None when the script is no named constant; the original SQL then labels them. -/
  label : Option Name := none

/-- Prepare the database-only replay for an arbitrary Lean predicate. It does not invent a
query for that predicate. The witness's logical refutation is checked separately. -/
def databaseReport (database : Expr) (text : Option String := none)
    (excluded : Array Name := #[]) (excludedLocals : Array FVarId := #[]) : TermElabM Report := do
  let (_, construction) ← Replay.construction database text excluded excludedLocals
  return { construction, sqlite := construction ++ "\n;\n" }

/-- Assemble a replay from previously checked construction, source and observations.
This formatter enforces the shell binding-table restriction and retains original statements;
constructing a report does not itself certify any of these inputs. -/
def render (construction : String) (source : ScriptText) (outputs : List Output) : TermElabM Report := do
  let bound := source.items.any (fun item => !item.parameters.isEmpty)
  if bound && (mentionsBindingTable construction || mentionsBindingTable source.text) then
    throwError "SQL replay is unavailable: the SQL can observe or change the shell binding table"
  let mut sqlite := ".bail off\n" ++ construction ++
    "\n;\nPRAGMA foreign_keys=OFF;\nPRAGMA recursive_triggers=OFF;\n" ++
    (if bound then ".parameter init\n" else "")
  for (item, (_, values)) in source.items.toList.zip source.value.statements do
    checkSystem "SQL replay formatting"
    let some bindings := bindingsSql item.parameters values
      | throwError "a parameter has no exact SQLite spelling; use a native SQLite value"
    let (start, stop) := statementRange item.statement
    let original := String.fromUTF8! (source.text.toUTF8.extract start stop)
    sqlite := sqlite ++ bindings ++ original ++ "\n;\n"
  return { construction
           original := some source.text
           bindings := source.value.statements.map (·.2)
           outputs, sqlite }

/-- Prepare a script replay from checked values and validated original text. Explicit text
inputs remain available for hand-built terms. The shell continues after SQL errors, matching
the script runner, and resets construction settings before the claim's statements. -/
def scriptReport (database script : Expr) (databaseText scriptSource : Option String := none)
    (excluded : Array Name := #[]) (excludedLocals : Array FVarId := #[]) : TermElabM Report := do
  let (value, construction) ← Replay.construction database databaseText excluded excludedLocals
  let source ← scriptText script scriptSource excluded excludedLocals
  let outputs ← match observations value source.value with
    | .ok outputs => pure outputs
    | .error reason => throwError "SQL replay is unavailable: {reason}"
  render construction source outputs

end Belay.Sqlite.Replay
