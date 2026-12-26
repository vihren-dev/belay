module

public import Belay.Sqlite.Model.Execution.State.SqlState
import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics

public section

set_option doc.verso true

/-! Connection transitions for one statement, including transaction snapshots and error handling. -/

namespace Belay.Sqlite.Model

/-- One statement at its supplied zero-based position with its effect. BEGIN records a
snapshot; COMMIT clears it; ROLLBACK restores it. Repeated BEGIN or transaction
closure without a snapshot halts with an error. Other statements use
the effect, which {lit}`advance` computes at the clock value of the position
({name}`SqlStateData.clock`); an error retains any open transaction, except a ROLLBACK failure,
which rolls it back ({name}`SqlState.failed`). -/
def advanceWith (position : Nat) (statement : Resolved.Statement) (state : SqlState) (effect : Effect) :
    SqlTransition :=
  match statement with
  | .begin => match state.snapshot with
    | some _ => .halt (state.finish (.failure position .transactionAlreadyActive state.database))
    | none => .next { state with snapshot := some state.database }
  | .commit => match state.snapshot with
    | none => .halt (.failure position .noActiveTransaction state.database)
    | some _ => .next { state with snapshot := none }
  | .rollback => match state.snapshot with
    | none => .halt (.failure position .noActiveTransaction state.database)
    | some original => .next { state with database := original, snapshot := none }
  | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .drop .. | .insert .. | .upsert .. | .insertSelect .. | .update ..
  | .delete ..
  | .prepareError _ | .query .. | .setting .. =>
    state.publish position effect

/-- The transition of a statement after its run ({name}`StatementRun`): {name}`advanceWith` of
its effect, with its counts for the counters ({name}`SqlTransition.counted`). -/
def advanceRun (position : Nat) (statement : Resolved.Statement) (state : SqlState) (run : StatementRun) :
    SqlTransition :=
  (advanceWith position statement state run.effect).counted run.counts

/-- The statements of a script with the values bound to each: statement {lit}`i` (from 0) gets
item {lit}`i` of {lit}`values`, or the empty list when {lit}`values` has no such item. For
example, {lean}`bindValues [1, 2] [[.integer 5]] = [(1, [.integer 5]), (2, [])]`. Use
{lean}`([] : List (List Value))` as {lit}`values` for a script that binds no values. -/
def bindValues {α : Type} : List α → List (List Value) → List (α × List Value)
  | [], _ => []
  | statement :: rest, values => (statement, values.headD []) :: bindValues rest values.tail

/-! Script execution by advancing one resolved statement at a time with bound values. -/

/-- Evaluate one statement with the values bound to its parameters at its supplied zero-based
position ({name}`advanceRun` of its run at the clock value of the position,
{name}`runStatement`). -/
def advance (position : Nat) (statement : Resolved.Statement) (parameters : List Value) (state : SqlState) :
    SqlTransition :=
  advanceRun position statement state (SqlState.statementRun state (state.clock position) parameters statement)

/-- Execute the script from a supplied position and connection state, each statement with the
values bound to its parameters ({name}`bindValues` binds a list of lists). A halt stops
the script; a continuing transition advances the position. EOF finishes the
current state and preserves an open transaction. The idle wrapper starts at position zero. -/
def runSqlFrom (position : Nat) (script : List (Resolved.Statement × List Value)) (state : SqlState) : Outcome :=
  match script with
  | [] => state.finish (.success state.database)
  | (statement, parameters) :: rest => match advance position statement parameters state with
    | .halt outcome => outcome
    | .next next => runSqlFrom (position + 1) rest next

/-- Execute a resolved script from position zero outside a transaction. Use
{name}`runSqlFrom` for an explicit position/state. A file is not implicitly atomic;
transaction control must be supplied in its statements. -/
def runSql (script : List (Resolved.Statement × List Value)) (database : Database) : Outcome :=
  runSqlFrom 0 script { database := database }

end Belay.Sqlite.Model
