module

public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import Belay.Sqlite.Model.Mutation.Exec -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! The results that SQLite may give for a statement that runs (ADR 0018, D6, ADR 0034): for a
query, one ranked result ({name}`Belay.Sqlite.Model.Bags.Ranked`) for each choice of rows that a
window may make, each tie group a bag. The rows that SQLite gives are a list that one of these
results permits. -/

namespace Belay.Sqlite.Model

/-- The results that SQLite may give for a statement with the values bound to its parameters,
for a query that succeeds
({name}`Resolved.Query.possibleOn`); none for every other statement and for a query that fails. -/
def possibleOutput (clock : Int) (parameters : List Value) (statement : Resolved.Statement) (before : SqlState)
    (transition : SqlTransition) (initial : Option Database := none) : Option (List (Bags.Ranked ResultRow)) :=
  match statement, transition with
  | .query query subqueries, .next _ =>
    query.possibleOn clock (before.counters.view statement.counterReads) parameters before.database subqueries initial
  | .query .., .halt _ => none
  | .createTableAs .., _ | .createTable .., _ | .createView .., _ | .createIndex .., _ | .createTrigger .., _ | .addColumn .., _ | .rewrite _, _ | .dropColumn .., _ | .drop .., _ | .begin, _
  | .commit, _ | .rollback, _ | .insert .., _ | .upsert .., _ | .insertSelect .., _ | .update .., _ | .delete .., _ | .prepareError _, _
  | .setting .., _ => none

/-! The output of each statement that runs: its result column names, its rows and its number of
changes, computed from the statement's transition, without a second evaluator; and SQLite's
primary result code of a statement error. The conformance harness compares these outputs with
native SQLite (ADR 0005), and the user surface shows them (ADR 0017, D3). -/

/-- The {lit}`RETURNING` rows of a write: each {lit}`RETURNING` expression evaluated over
each written row in the statement's evaluation context, in order. A write without
{lit}`RETURNING` returns no rows. -/
def returnedRows (context : Resolved.EvalContext) (returning : List (Resolved.Expr × String)) (written : List (List Value)) :
    List ResultRow :=
  if returning.isEmpty then [] else written.map fun row => returning.map fun (expression, _) => expression.eval context row

/-- Observe the literal-DML domain of a statement with the values bound to its parameters;
unsupported output capability is explicit.
Transitions and failure status come from production advance, never a second
evaluator. The change count of a write is {lit}`changes` of the counts of its run
({name}`StatementRun.counts`), which the run of the statement computed together with its effect
(ADR 0024, D2): a successful INSERT changes one row per VALUES row and a successful
UPDATE changes each row that its filter selects; their {lit}`RETURNING` rows are
{name}`returnedRows` of the cells of the inserted rows (with the rowid of a NULL rowid
alias), or of the new values of the selected rows. A successful INSERT with
{lit}`ON CONFLICT` clauses changes each row that it inserted or updated, and its
{lit}`RETURNING` rows are {name}`returnedRows` of those rows in row order
({name}`LiteralData.upsertRun`); skipped and deleted rows are not counted, and a FAIL
failure counts the rows before the failing one. A
successful DELETE changes each row that its filter selects, and its {lit}`RETURNING` rows
are {name}`returnedRows` of the old values of those rows. UPDATE and DELETE return their
rows in scan order ({name}`Belay.Sqlite.Model.Table.scanRows`): rowid order, or key order for a
{lit}`WITHOUT ROWID` table. A write that fails a
constraint or a rowid alias ({lit}`datatype mismatch`) returns its {lit}`RETURNING` names
and no rows. A query has its result column
names and the rows of {name}`Resolved.Query.run` over the table before it, and no
change count; a query whose table is missing has no output. A query that fails with
{lit}`integer overflow` has its column names and no rows when it has no
{lit}`GROUP BY`; with {lit}`GROUP BY`, SQLite may return the rows of other groups
before the failing one, in an order the model does not describe, so it has no output. A
query whose JSON function fails, which has no {lit}`FROM` and so at most one row, has its
column names and no rows, and so has a query that fails with {lit}`datatype mismatch` because a
value of its window is not an integer, which SQLite reads before the first row. A write that
checks foreign keys (ADR 0018, D4) has the rows that its keys' run wrote
({name}`StatementRun.keyRows`) and the counts of its run: its {lit}`RETURNING` rows and change count
when it succeeds, and its {lit}`RETURNING` names, no rows and the rows that a FAIL failure kept when
it fails a constraint. An INSERT from a query, which keeps the same outputs, also has them when it
fails with {lit}`integer overflow` or a function error while it reads its source: its {lit}`RETURNING` names,
no rows and the changes of its run. A setting pragma ({lit}`PRAGMA setting = value`) has no output columns. -/
def statementOutput (clock : Int) (parameters : List Value) (statement : Resolved.Statement) (before : SqlState)
    (run : StatementRun) (transition : SqlTransition) : Option StatementOutput :=
  let counters := before.counters.view statement.counterReads
  let successful := match transition with | .next _ => true | .halt _ => false
  let constraintFailure := (haltError transition).any ExecutionError.failsWrite
  let overflow := haltError transition == some .integerOverflow
  let functionFailure := haltError transition == some .functionError
  let mismatch := haltError transition == some .datatypeMismatch
  match statement with
  | .insert target rows returning subqueries none =>
    let context := Resolved.statementContext clock counters parameters before.database subqueries
    let names := returning.map (·.2)
    if successful then do
      let table ← before.database.table target
      let values := Resolved.rowsAt context table.shape.columns rows
      let written := ((LiteralData.inserted table values).rows.drop table.rows.length).map (·.values)
      return ⟨names, returnedRows context returning written, some (run.counts.changes.getD 0)⟩
    else if constraintFailure then some ⟨names, [], some (run.counts.changes.getD 0)⟩ else none
  | .upsert target rows clauses returning algorithm subqueries none =>
    let context := Resolved.statementContext clock counters parameters before.database subqueries
    let names := returning.map (·.2)
    let rows := (before.database.table target).map fun table =>
      LiteralData.upsertRun context (before.database.keys target table)
        (before.database.catalog.writePolicy target table.shape algorithm) clauses table
        (Resolved.rowsAt context table.shape.columns rows)
    if successful then do
      let (_, written) ← (← rows).toOption
      return ⟨names, returnedRows context returning (written.map (·.values)), some (run.counts.changes.getD 0)⟩
    else if constraintFailure then some ⟨names, [], some (run.counts.changes.getD 0)⟩ else none
  | .update target assignments filter returning subqueries none =>
    let context := Resolved.statementContext clock counters parameters before.database subqueries
    let names := returning.map (·.2)
    if successful then do
      let table ← before.database.table target
      let chosen := table.scanRows.filter (LiteralData.selected context filter)
      let written := chosen.map fun row => (LiteralData.assign context table.shape.columns assignments row).values
      return ⟨names, returnedRows context returning written, some (run.counts.changes.getD 0)⟩
    else if constraintFailure then some ⟨names, [], some (run.counts.changes.getD 0)⟩ else none
  | .delete target filter returning subqueries none =>
    let context := Resolved.statementContext clock counters parameters before.database subqueries
    let names := returning.map (·.2)
    if successful then do
      let table ← before.database.table target
      let chosen := table.scanRows.filter (LiteralData.selected context filter)
      return ⟨names, returnedRows context returning (chosen.map (·.values)), some (run.counts.changes.getD 0)⟩
    else none
  | .query query subqueries =>
    let context := Resolved.statementContext clock counters parameters before.database subqueries
    if successful then
      let ran := query.runOn clock counters parameters before.database subqueries
      match query.nestedAnswer subqueries context before.database none ran with
      | some (.rows sample _) => some ⟨query.names, sample.groups.flatten, none⟩
      | none => ran.map fun pair => ⟨query.names, pair.2.rows, none⟩
      | some .refused | some .overflow | some .mismatch | some .function => none
    else if (overflow && query.groupBy.isEmpty) || functionFailure || mismatch then
      some ⟨query.names, [], none⟩
    else none
  | .insertSelect _ _ _ _ returning _ subqueries _ =>
    let context := Resolved.statementContext clock counters parameters before.database subqueries
    let written := run.keyRows.getD []
    if successful then
      some ⟨returning.map (·.2), returnedRows context returning (written.map (·.values)), some (run.counts.changes.getD 0)⟩
    else if constraintFailure || overflow || functionFailure then
      some ⟨returning.map (·.2), [], some (run.counts.changes.getD 0)⟩
    else none
  | .insert _ _ returning subqueries (some _) | .upsert _ _ _ returning _ subqueries (some _)
  | .update _ _ _ returning subqueries (some _) | .delete _ _ returning subqueries (some _) =>
    let context := Resolved.statementContext clock counters parameters before.database subqueries
    let written := run.keyRows.getD []
    if successful then
      some ⟨returning.map (·.2), returnedRows context returning (written.map (·.values)), some (run.counts.changes.getD 0)⟩
    else if constraintFailure then some ⟨returning.map (·.2), [], some (run.counts.changes.getD 0)⟩ else none
  | .prepareError (.dependentObject .table _ (.afterAddColumn stored quickCheck) _) =>
    some ⟨generatedCheckNames stored quickCheck, [], none⟩
  | .addColumn _ column refuses => some ⟨addColumnOutputNames column refuses, [], none⟩
  | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .rewrite _ | .dropColumn .. | .drop .. | .begin | .commit | .rollback | .prepareError _
  | .setting .. => some ⟨[], [], none⟩

/-! What one statement of a run gives (ADR 0017, D3): its rows, its number of changes, its
error code, every result that SQLite may give for it, or the reason why the model does not
describe it. The run of {lit}`ScriptRun.lean` gives one output for each
statement that it runs. -/

/-- The output of a statement from its transition, from its run ({name}`StatementRun`) and from
what the model computes for it with the values bound to its parameters
({name}`statementOutput`, {name}`possibleOutput`):

* a statement that stops with an error gives {name}`Output.error` of its primary result code,
  except {lean}`ExecutionError.unmodeled`, which gives {name}`Output.unmodeled`;
* a query that succeeds gives {name}`Output.permitted` of its sample when the model does not list
  its results ({name}`Resolved.Query.permittedOn`), and else {name}`Output.ofResults` of its
  possible results;
* a write with {lit}`RETURNING` that succeeds gives its rows as one bag ({name}`Output.bag`),
  because SQLite promises no order for them;
* every other statement that succeeds gives {name}`Output.done` of its number of changes, 0
  when it has none;
* a statement for which the model gives no output gives {name}`Output.unmodeled`.

The optional {lit}`initial` database is the one that the sources of the initial origin of a query read in a
two-state observation; use none otherwise. -/
def Output.ofStep (clock : Int) (parameters : List Value) (statement : Resolved.Statement) (before : SqlState)
    (run : StatementRun) (transition : SqlTransition) (initial : Option Database := none) : Output :=
  match haltError transition with
  | some .unmodeled => .unmodeled unmodeledHere
  | some failure@(.prepare _) | some failure@.transactionAlreadyActive | some failure@.noActiveTransaction
  | some failure@.constraintViolation | some failure@.constraintFail | some failure@.constraintRollback
  | some failure@.databaseFull | some failure@.integerOverflow | some failure@.datatypeMismatch | some failure@.functionError
  | some failure@.nullColumnDefault | some failure@.nonConstantColumnDefault | some failure@.checkColumnDefault | some failure@(.generatedColumn _)
  | some failure@.referenceColumnDefault =>
    .error failure.primaryCode
  | none => match statement with
    | .query query subqueries =>
      match query.permittedOn clock (before.counters.view statement.counterReads) parameters
          before.database subqueries initial with
      | some sample => .permitted sample
      | none => match possibleOutput clock parameters statement before transition initial with
        | some results => .ofResults results
        | none => .unmodeled "the model gives no result for this query"
    | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .drop .. | .begin | .commit
    | .rollback | .insert .. | .upsert .. | .insertSelect .. | .update .. | .delete .. | .prepareError _ | .setting .. =>
      match statementOutput clock parameters statement before run transition with
      | some output =>
        if statement.returnsRows then Output.bag output.rows else .done (output.changes.getD 0)
      | none => .unmodeled "the model gives no output for this statement"

/-! One possible execution of a statement (ADR 0019, D4, amended 2026-10-25; ADR 0012,
clarification of 2026-10-25). A statement can have several admitted results: an index can change
rowids, partial writes and the precedence of errors. Each result is a complete execution with its
own output and its own connection. A later statement runs from the connection of the execution that
reached it, and a part of one execution is never combined with a part of another.
{lit}`ScriptRun.lean` gives the executions of a statement ({lit}`RunStep`), and
{lit}`State.ScriptRunAllLaws.lean` gives the complete executions of a script. -/

/-- One possible execution of a statement on a connection: the output that it gives and the
connection that it leaves, with its database, counters, transaction and settings. For example, an
UPDATE that changes one row has one execution, with the output {lean}`Output.done 1`. -/
structure StatementExecution where
  /-- The output of the statement in this execution. It is never {name}`Output.unmodeled`: a
  statement that the model does not describe has no execution. -/
  output : Output
  /-- The connection after the statement in this execution. -/
  next : Connection

/-- The execution that a run of a statement gives, from the values bound to its parameters, the
connection before the statement, the resolved statement, the resolution state {lit}`after` it, its
clock value, its run and the transition of that run: the output {name}`Output.ofStep` and the
connection {name}`Connection.afterStep` with the counts of the run. It is the reason when the output
is {name}`Output.unmodeled`, because such a statement has no execution. -/
def StatementExecution.ofRun (parameters : List Value) (connection : Connection) (resolved : Resolved.Statement)
    (after : ResolveState) (value : Int) (run : StatementRun) (transition : SqlTransition) :
    Except String StatementExecution :=
  match Output.ofStep value parameters resolved connection.state run transition with
  | .unmodeled reason => .error reason
  | output@(.rows _) | output@(.done _) | output@(.error _) | output@(.oneOf _)
  | output@(.permitted _) =>
    .ok { output, next := connection.afterStep after run.counts transition }

/-- A further execution of a statement together with the run and the transition that gave it. A
user of the model that needs more than the output and the connection of an execution, such as the
conformance runner that observes the state after the statement, reads them here. -/
structure StatementExecution.Traced where
  /-- The execution: its output and its connection after the statement. -/
  execution : StatementExecution
  /-- The run of the statement that gave this execution. -/
  run : StatementRun
  /-- The transition of that run on the connection before the statement. -/
  transition : SqlTransition

/-- Resolve one alternative on its own. A missing output is local to this
branch. The trace retains the run and transition of the same execution. -/
def StatementExecution.traceAlternative (index : Nat) (parameters : List Value)
    (connection : Connection) (resolved : Resolved.Statement) (after : ResolveState)
    (value : Int) (alternative : StatementRun.Alternative) : Except String StatementExecution.Traced :=
    let alternativeRun := alternative.toRun
    let transition := advanceRun index resolved connection.state alternativeRun
    (StatementExecution.ofRun parameters connection resolved after value alternativeRun transition).map
      fun execution => { execution, run := alternativeRun, transition }

/-- The further executions of a statement at an index, from the values bound to its parameters, the
connection before the statement, the resolved statement, the resolution state {lit}`after` it, its
clock value and its run: for each alternative of the run ({name}`StatementRun.alternatives`), the
execution that it gives ({name}`StatementExecution.ofRun`), with its run and the transition of
{name}`advanceRun` on the connection before the statement. It is the reason when an alternative has
no output. For a run without alternatives it is the empty list. -/
def StatementExecution.ofAlternatives (index : Nat) (parameters : List Value) (connection : Connection)
    (resolved : Resolved.Statement) (after : ResolveState) (value : Int) (run : StatementRun) :
    Except String (List StatementExecution.Traced) :=
  run.alternatives.mapM (fun alt => traceAlternative index parameters connection resolved after value alt)

/-- The executions that an execution with several permitted results stands for: for the output
{name}`Output.oneOf`, one execution with {name}`Output.rows` for each listed result, all with the
same next connection; every other execution stands for itself, also one with the output
{name}`Output.permitted`, whose results the model does not list. This is the correspondence between
the permitted results of a query on one unchanged state and executions that share their next state.
For example, a query with the two permitted results {lit}`[[1]]` and {lit}`[[2]]` stands for two
executions with the outputs {lit}`rows [[1]]` and {lit}`rows [[2]]` and the same connection. -/
def StatementExecution.expand (execution : StatementExecution) : List StatementExecution :=
  match execution.output with
  | .oneOf results => results.map fun rows => { execution with output := .rows rows }
  | .rows _ | .done _ | .error _ | .unmodeled _ | .permitted _ => [execution]

end Belay.Sqlite.Model
