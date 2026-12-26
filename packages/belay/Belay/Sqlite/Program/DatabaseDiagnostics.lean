import Belay.Sqlite.Program.StatementDiagnostics

set_option doc.verso true

namespace Belay.Sqlite

/-- The message of a statement that has more than one possible execution in the model. A {lit}`db!` text
builds one database, so the statement must have one execution. -/
def ambiguousMessage : String :=
  "the model gives this statement more than one possible result, and db! builds one database; " ++
    "change the statement so that its result is the same in every case, or remove it"

open Belay.Sqlite.Model

/-- What the user can do after the error of the statement, appended to SQLite's message. A
failed {lit}`CREATE UNIQUE INDEX` writes no row, so its text names the rows of the table and the
index. The texts of a function failure, and of a constraint failure in a write that can fire a
trigger or that checks foreign keys ({name}`triggerOrKeyConstraintMessage`), say it already. -/
def failureAction (statement : Resolved.Statement) : ExecutionError → String
  | .transactionAlreadyActive | .noActiveTransaction =>
    "; remove the statement, or add the BEGIN or COMMIT that it needs"
  | .databaseFull | .integerOverflow | .datatypeMismatch | .nullColumnDefault | .nonConstantColumnDefault
  | .checkColumnDefault | .generatedColumn _ | .referenceColumnDefault | .unmodeled | .prepare _ =>
    "; correct the statement, or the statements before it that give the data that it reads"
  | .constraintViolation | .constraintFail | .constraintRollback => match statement with
    | .createIndex .. => "; remove the rows whose values of the index are equal, or change the index"
    | .insert .. | .upsert .. | .insertSelect .. | .update .. | .delete .. | .drop .. | .createTableAs .. | .createTable .. | .createView .. | .createTrigger ..
    | .addColumn .. | .begin | .commit | .rollback | .prepareError _ | .query .. | .setting .. | .rewrite _ | .dropColumn .. =>
      match statement.writeRules with
      | some _ => ""
      | none => "; correct the row, or the statement that writes it"
  | .functionError => ""

/-! The errors that {lit}`db! r"..."` shows in the SQL text, as byte ranges of the text. The text
runs on the empty database statement by statement, as {lit}`Database.Raw.run` runs it: a
statement that fails shows at the statement, a prepare error at its name, and the statement that
ends the run at the node of its restriction or at the statement. -/

open Belay.Sqlite.Model Translation

/-- The message of a statement whose output has the result code but for which
{name}`runScriptStepFailure` gives no error. {name}`runScriptStep_error_failure` proves that
this does not occur; the text is there so that the match has a message for every case. -/
def missingFailureMessage (code : Nat) : String :=
  s!"the model gives the statement SQLite's result code {code} but no error for it. This is a " ++
    "defect of the model; report the SQL text to the maintainers of the model"

/-- The error of a statement whose output is {name}`Output.error` with the code, in two parts.
The diagnostic holds SQLite's message: a prepare error at its name ({name}`prepareDiagnostic`),
and every other error at the statement, with {name}`ExecutionError.message` for the clock value of
the statement ({name}`statementClock`; 0 when the statement does not read the clock), the
counters that the statement reads, the values bound to its parameters, and the database of the
connection. The text is what the user can do next ({name}`failureAction`), which is empty for a
prepare error. The error comes from {name}`runScriptStepFailure` with the same clock, index,
connection and values, which runs the statement as the run does and gives an error of that code
for each such output ({name}`runScriptStep_error_failure`); when it gives none, the message is
{name}`missingFailureMessage`. A caller that compares SQLite's message uses the diagnostic. -/
def failureParts (clock : Option Clock) (bytes : ByteArray) (index : Nat) (connection : Connection)
    (item : Located Syntax.Statement) (values : List Value) (code : Nat) : Diagnostic × String :=
  let (start, stop) := statementRange item
  let database := connection.state.database
  match runScriptStepFailure runContext clock index connection item.value values with
  | some (_, .prepare error) => (prepareDiagnostic bytes item error, "")
  | some (statement, failure@.unmodeled) | some (statement, failure@.transactionAlreadyActive)
  | some (statement, failure@.noActiveTransaction) | some (statement, failure@.constraintViolation)
  | some (statement, failure@.constraintFail) | some (statement, failure@.constraintRollback)
  | some (statement, failure@.databaseFull) | some (statement, failure@.integerOverflow) | some (statement, failure@.datatypeMismatch)
  | some (statement, failure@.functionError) | some (statement, failure@.nullColumnDefault)
  | some (statement, failure@.nonConstantColumnDefault) | some (statement, failure@.checkColumnDefault) | some (statement, failure@(.generatedColumn _))
  | some (statement, failure@.referenceColumnDefault) =>
    ({ start, stop, message := failure.message ((statementClock clock index statement).getD 0)
        (connection.state.counters.view statement.counterReads) values statement database },
      failureAction statement failure)
  | none => ({ start, stop, message := missingFailureMessage code }, "")

/-- The error of a statement of a text, which binds no values, whose output is
{name}`Output.error` with the code: {name}`failureParts` without a clock and without values,
with the action appended to the message. -/
def failureDiagnostic (bytes : ByteArray) (index : Nat) (connection : Connection)
    (item : Located Syntax.Statement) (code : Nat) : Diagnostic :=
  let (diagnostic, action) := failureParts none bytes index connection item [] code
  { diagnostic with message := diagnostic.message ++ action }

/-- The errors of a statement with its output: {name}`failureDiagnostic` for
{name}`Output.error`, and none for every other output. -/
def outputDiagnostics (bytes : ByteArray) (index : Nat) (connection : Connection)
    (item : Located Syntax.Statement) : Output → List Diagnostic
  | .error code => [failureDiagnostic bytes index connection item code]
  | .rows _ | .done _ | .oneOf _ | .unmodeled _ | .permitted _ => []

/-- The error of the statement that ends the run, with the reason of the run: when the
statement resolves to a restriction against the connection, the restriction at its node
({name}`restrictionDiagnostic`); otherwise the reason at the statement, for example
{name}`clockUnmodeled` for a statement that reads the clock. -/
def endedDiagnostic (connection : Connection) (item : Located Syntax.Statement) (reason : String) :
    Diagnostic :=
  match resolveStatement runContext connection.resolveState item.value with
  | .error restriction => restrictionDiagnostic item restriction
  | .ok _ => let (start, stop) := statementRange item; { start, stop, message := reason }

/-- The error of a statement with further executions ({name}`RunStep.continued`): the message
{name}`ambiguousMessage` at the statement. A statement with one execution gives none. -/
def ambiguousDiagnostics (item : Located Syntax.Statement) : List α → List Diagnostic
  | [] => []
  | _ :: _ => let (start, stop) := statementRange item; [{ start, stop, message := ambiguousMessage }]

/-- The message of a text that leaves a transaction open at its end. -/
def openTransactionMessage : String :=
  "the text of db! leaves a transaction open at its end; end the transaction with COMMIT, " ++
    "or remove its BEGIN"

/-- The error of a run that reaches the end of a text of {lit}`size` bytes with a transaction
open: at the end of the text. A run that ends early at a statement does not give it, because
the statements after that statement do not run, and one of them can end the transaction, as in
{lit}`BEGIN; SELECT CURRENT_TIMESTAMP; COMMIT`. -/
def endDiagnostics (size : Nat) (connection : ConnectionData (SqlStateData α)) : List Diagnostic :=
  match connection.state.snapshot with
  | some _ => [{ start := size, stop := size, message := openTransactionMessage }]
  | none => []

/-- Run the statements of a text in order from a zero-based index on the connection, each with
{name}`runScriptStep`, no values, no clock and the surface's context, and give the errors and the connection at the
end. Each statement that fails gives its error ({name}`outputDiagnostics`), and the run goes on.
A statement with more than one possible execution gives {name}`ambiguousDiagnostics`, and the run
goes on from the model's own execution. A statement that ends the run gives {name}`endedDiagnostic`,
and the statements after it give no error. A run that reaches the end of the text with an open transaction gives
{name}`endDiagnostics`; a run that ends early does not, because the statements that do not run
can end the transaction. -/
def runDiagnosticsFrom (bytes : ByteArray) (index : Nat) (connection : Connection) :
    List (Located Syntax.Statement) → List Diagnostic × Connection
  | [] => (endDiagnostics bytes.size connection, connection)
  | item :: rest => match runScriptStep runContext none index connection item.value [] with
    | .ended reason => ([endedDiagnostic connection item reason], connection)
    | .continued output next others =>
      let later := runDiagnosticsFrom bytes (index + 1) next rest
      (outputDiagnostics bytes index connection item output ++ ambiguousDiagnostics item others ++ later.1, later.2)

/-- For every text, index, connection and list of statements: the connection at the end of
{name}`runDiagnosticsFrom` is the connection at the end of {name}`runScriptFrom` over the same
statements, each with no values, without a clock, with the surface's context. So the errors come from the model's run, and not from a
second definition of it. Proof sketch: induction on the statements; both functions take the
same step for each statement. -/
theorem runDiagnosticsFrom_connection (bytes : ByteArray) :
    ∀ (index : Nat) (connection : Connection) (items : List (Located Syntax.Statement)),
      (runDiagnosticsFrom bytes index connection items).2 =
        (runScriptFrom runContext none index connection (items.map fun item => (item.value, []))).connection
  | _, _, [] => rfl
  | index, connection, item :: rest => by
    simp only [runDiagnosticsFrom, runScriptFrom, List.map]
    cases runScriptStep runContext none index connection item.value [] with
    | ended reason => rfl
    | continued output next others => exact runDiagnosticsFrom_connection bytes (index + 1) next rest

/-- The errors of the statements of a {lit}`db!` text, run on the empty database
({name}`runDiagnosticsFrom` from index 0), and the connection at the end. -/
def runDiagnostics (bytes : ByteArray) (items : List (Located Syntax.Statement)) : List Diagnostic × Connection :=
  runDiagnosticsFrom bytes 0 Database.empty.raw.connection items

/-- For every text and list of statements: the connection at the end of
{name}`runDiagnostics` is the connection at the end of {name}`Database.Raw.run` of the script
of the statements, each with no values, on the empty database. Proof sketch: {name}`runDiagnosticsFrom_connection`
from index 0. -/
theorem runDiagnostics_connection (bytes : ByteArray) (items : List (Located Syntax.Statement)) :
    (runDiagnostics bytes items).2 = (Database.Raw.run {} ⟨items.map fun item => (item.value, [])⟩).connection :=
  runDiagnosticsFrom_connection bytes 0 _ items

/-- Report an error against the image and counters used for the failing
statement. A preparation error highlights its name. -/
private def sessionFailure (bytes : ByteArray) (index : Nat) (connection : SchemaConnection)
    (item : Located Syntax.Statement) (execution : SchemaExecution) (code : Nat) : Diagnostic := Id.run do
  let (start, stop) := statementRange item
  let missing := { start, stop, message := missingFailureMessage code : Diagnostic }
  let some failure := haltError execution.transition | return missing
  if let .prepare error := failure then return prepareDiagnostic bytes item error
  let .ok plan := connection.prepare runContext item.value | return missing
  let some database := connection.state.database.get plan.slot | return missing
  let statement := plan.statement
  let counters := connection.state.counters.view statement.counterReads
  let message := failure.message ((statementClock none index statement).getD 0) counters [] statement database
  return { start, stop, message := message ++ failureAction statement failure }

/-- Run a database literal with all open schemas. Use the same alternative
as the session runner and reject any additional execution of a statement.
Retain the preparation path when a restriction stops the run. -/
def runSessionDiagnosticsFrom (bytes : ByteArray) (index : Nat) (connection : SchemaConnection) :
    List (Located Syntax.Statement) → List Diagnostic × SchemaConnection
  | [] => (endDiagnostics bytes.size { state := connection.state.toSqlStateData }, connection)
  | item :: rest =>
    let (start, stop) := statementRange item
    match connection.step runContext none index item.value [] with
    | .error reason =>
      let diagnostic := match (connection.prepareTraced runContext item.value).1 with
        | .error restriction => restrictionDiagnostic item restriction
        | .ok _ => { start, stop, message := reason }
      ([diagnostic], connection)
    | .ok [] => ([{ start, stop, message := unmodeledHere }], connection)
    | .ok (first :: others) =>
      let errors := match first.output with
        | .error code => [sessionFailure bytes index connection item first code]
        | _ => []
      let later := runSessionDiagnosticsFrom bytes (index + 1) first.next rest
      (errors ++ ambiguousDiagnostics item others ++ later.1, later.2)

/-- The diagnostics use the session that execution reaches, including
the private TEMP image. Proof sketch: induct on the statements, splitting
on the same step and list of alternatives as the runner. -/
theorem runSessionDiagnosticsFrom_connection (bytes : ByteArray) :
    ∀ (index : Nat) (connection : SchemaConnection) (items : List (Located Syntax.Statement)),
      (runSessionDiagnosticsFrom bytes index connection items).2 =
        (runSchemaScript runContext none index connection (items.map fun item => (item.value, []))).connection
  | _, _, [] => rfl
  | index, connection, item :: rest => by
    simp only [runSessionDiagnosticsFrom, runSchemaScript, List.map]
    cases connection.step runContext none index item.value [] with
    | error => rfl
    | ok alternatives =>
      cases alternatives with
      | nil => rfl
      | cons first _ => exact runSessionDiagnosticsFrom_connection bytes (index + 1) first.next rest

/-- Evaluate a {lit}`db!` literal from empty MAIN and TEMP. The resulting
database exports MAIN only. -/
def databaseDiagnostics (bytes : ByteArray) (items : List (Located Syntax.Statement)) :
    List Diagnostic × Database.Raw :=
  let (diagnostics, next) := runSessionDiagnosticsFrom bytes 0 (editorSession Database.empty.raw.connection) items
  (diagnostics, next.state.database.main)

end Belay.Sqlite
