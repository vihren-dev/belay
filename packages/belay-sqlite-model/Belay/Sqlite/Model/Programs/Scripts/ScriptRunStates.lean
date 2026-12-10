import Belay.Sqlite.Model.Programs.Scripts.ScriptRunLaws

set_option doc.verso true

/-! The states of the run that continues after an error agree with those of
{name}`Belay.Sqlite.Model.runSqlFrom` (ADR 0017, D3, amended 2026-10-22). For a script that
resolution accepts, the run has the same state as {name}`Belay.Sqlite.Model.runSqlFrom` before
each statement up to the first error, and the same database after the first error, unless the
run ends earlier at a statement that the model does not describe, when the clock assignment of
the state fits the run's clock ({name}`Belay.Sqlite.Model.ClockFits`). The outputs agree by
{name}`Belay.Sqlite.Model.runScriptFrom_agrees`. -/

namespace Belay.Sqlite.Model

/-- The states of {name}`runSqlFrom` of statements with values: the state before each statement
that it reaches and, when
no statement halts, the state at the end; and the outcome of the statement that halts, when one
does. For example, a script of one statement that halts with an outcome gives the state before
it and the outcome. -/
def sqlStatesFrom (position : Nat) : List (Resolved.Statement × List Value) → SqlState → List SqlState × Option Outcome
  | [], state => ([state], none)
  | (statement, parameters) :: rest, state => match advance position statement parameters state with
    | .halt outcome => ([state], some outcome)
    | .next next =>
      let later := sqlStatesFrom (position + 1) rest next
      (state :: later.1, later.2)

/-- For every position, script of statements with values and state: the first state of {name}`sqlStatesFrom` is the state.
Proof sketch: by cases on the script and on the transition. -/
theorem sqlStatesFrom_head (position : Nat) (script : List (Resolved.Statement × List Value)) (state : SqlState) :
    (sqlStatesFrom position script state).1[0]? = some state := by
  cases script with
  | nil => rfl
  | cons statement rest =>
    simp only [sqlStatesFrom]
    split <;> rfl

/-- For every connection, resolution state, counts and outcome: the database of the connection after the
outcome ({name}`Connection.afterError`) is the outcome's database ({name}`Outcome.database`).
Proof sketch: for each constructor of the outcome, both sides are the same database by
definition. -/
theorem Connection.afterError_database (connection : Connection) (after : ResolveState) (counts : Counts)
    (outcome : Outcome) : (connection.afterError after counts outcome).state.database = outcome.database := by
  cases outcome <;> rfl

end Belay.Sqlite.Model
