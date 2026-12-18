module

public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptTraceLaws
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

/-! A query context can observe both the connection’s database and an initial database. -/

/-- The context in which a query statement on a connection evaluates its query when it is observed with an initial
database: the clock value 0, the counters that the statement reads, the values bound to its parameters, the database
of the connection, the subqueries, and the initial database ({name}`Resolved.statementContext`). -/
abbrev Connection.queryContextFrom (connection : Connection) (parameters : List Value) (query : Resolved.Query)
    (subqueries : List Resolved.Query) (initial : Database) : Resolved.EvalContext :=
  Resolved.statementContext 0 (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
    parameters connection.state.database subqueries (some initial)

end Belay.Sqlite.Model
