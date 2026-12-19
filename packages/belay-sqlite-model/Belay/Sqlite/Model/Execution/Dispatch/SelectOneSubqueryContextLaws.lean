module

public import Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
public import Belay.Sqlite.Model.Expressions.BoundContextLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
import all Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SelectCalmRuleLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementCalmLaws

public section

set_option doc.verso true

/-! The context of a statement with one subquery (ADR 0017, S4): for a calm statement, subquery 0
of its context is the run of the subquery in the context of the values. The statement
{lit}`SELECT 1 WHERE c` with the one subquery {lit}`SELECT e FROM t WHERE p` is calm when {lit}`c`,
{lit}`p` and {lit}`e` are calm, and quiet when they are quiet; with the count query {lit}`SELECT count(*) FROM t WHERE p` as its subquery, it is
calm when both conditions are calm. -/

namespace Belay.Sqlite.Model

/-- For every connection, values, query and calm statement of the query with one subquery, subquery 0 of the context
of the statement on the connection, for an outer row, is the run of that subquery
({name}`Resolved.Query.subqueryRun`) in the context of the values, over the database of the connection. Proof
sketch: simplify the statement context using the calm counter-read condition, then unfold
{name}`Resolved.subqueryContext`. -/
theorem Connection.queryContext_subquery_zero (connection : Connection) (parameters : List Value)
    (query inner : Resolved.Query) (calm : (Resolved.Statement.query query [inner]).Calm) (outer : List Value) :
    (connection.queryContext parameters query [inner]).subqueries 0 outer =
      inner.subqueryRun (Resolved.EvalContext.bound parameters) connection.state.database outer := by
  rw [Connection.queryContext_calm connection parameters query [inner] calm]
  exact Resolved.EvalContext.statement_one parameters connection.state.database inner outer

end Belay.Sqlite.Model
