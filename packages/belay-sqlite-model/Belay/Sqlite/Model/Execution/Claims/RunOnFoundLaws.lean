module

import Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
public import Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Query evaluation on a connection when the source rows are known. -/

namespace Belay.Sqlite.Model

/-- The context in which a query statement evaluates its query on the connection at a clock value:
the counters that the statement reads, the values bound to its parameters, the database of the
connection and the subqueries ({name}`Resolved.statementContext`). -/
abbrev Connection.queryContextAt (connection : Connection) (value : Int) (parameters : List Value)
    (query : Resolved.Query) (subqueries : List Resolved.Query) : Resolved.EvalContext :=
  Resolved.statementContext value
    (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
    parameters connection.state.database subqueries

/-- The context in which a query statement evaluates its query on the connection, without a clock:
{name}`Connection.queryContextAt` at the clock value 0. -/
abbrev Connection.queryContext (connection : Connection) (parameters : List Value) (query : Resolved.Query)
    (subqueries : List Resolved.Query) : Resolved.EvalContext :=
  connection.queryContextAt 0 parameters query subqueries

/-- For every query statement whose query has source rows {lit}`source`, the run of the query on the
connection is the run over these rows. Proof sketch: specialize {name}`Resolved.Query.runOn_of_source`
with the hypothesis {lit}`found`. -/
theorem Connection.runOn_of_found (connection : Connection) (parameters : List Value) (query : Resolved.Query)
    (subqueries : List Resolved.Query) (source : Resolved.SourceRows)
    (found : query.source (connection.queryContext parameters query subqueries) connection.state.database = some source) :
    query.runOn 0 (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries =
      some (source, query.run (connection.queryContext parameters query subqueries) source.rows) := by
  exact query.runOn_of_source _ _ _ _ _ _ _ found

end Belay.Sqlite.Model
