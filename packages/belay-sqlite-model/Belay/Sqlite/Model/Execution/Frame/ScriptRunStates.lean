module

public import Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRunLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SqlAdvance
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! States and the first halting outcome of {name}`Belay.Sqlite.Model.runSqlFrom`. -/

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

end Belay.Sqlite.Model
