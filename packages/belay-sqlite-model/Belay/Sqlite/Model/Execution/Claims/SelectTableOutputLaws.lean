module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ResolvedStepOutput
public import Belay.Sqlite.Model.Expressions.BoundContextLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Expressions.ExprFaultLaws
import Belay.Sqlite.Model.Forms.QuerySourceLaws
import Belay.Sqlite.Model.Query.Eval.FirstTableSourceLaws
import all Belay.Sqlite.Model.Execution.Claims.CounterexampleSelectExecutionRuleLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
import all Belay.Sqlite.Model.Execution.Claims.SelectExecutionRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SelectCalmRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SelectExecutionRuleLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementCalmLaws
import all Belay.Sqlite.Model.Execution.State.StatementClock

public section

set_option doc.verso true

/-! The output of a calm query over the rows scanned from one table. -/

namespace Belay.Sqlite.Model

variable {permits : Bags.Ranked (List Value) → Prop}

/-- At any clock, index and connection with a table at the given position, the output of a calm
one-table query returns a ranked result with a property ({name}`Output.returnsResult`) exactly when
every result that the model permits for its scan has that property. The source is the first table, the query is simple, the window binds without
parameters, the scan rules out overflow in any arrangement of the rows
({name}`Resolved.Query.overflowOutcome`), and the statement has no permitted output
({name}`Resolved.Query.permittedOn`). An uncertain DISTINCT needs no premise: the meaning covers
the statement, and the premise on the permitted output rules such a DISTINCT out. Proof sketch:
{name}`Connection.SelectReady.of_faultless` supplies readiness and {name}`resolvedStepOutput_select`
evaluates the output in the context of the bound parameter values. -/
theorem resolvedStepOutput_calm_scan (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) {query : Resolved.Query} {position : Nat} {table : Table}
    (sources : query.sources = [.first position]) (present : connection.state.database.table position = some table)
    (calm : (Resolved.Statement.query query []).Calm) (single : query.compound = none)
    (limitParameter : query.limitParameter = none) (offsetParameter : query.offsetParameter = none)
    (noOverflow : query.overflowOutcome (Resolved.EvalContext.bound parameters) (Resolved.sourceRows
      table) =
      some false)
    (listed : query.permittedOn 0
      (connection.state.counters.view (Resolved.Statement.query query []).counterReads)
      parameters connection.state.database [] = none)
    (property : Bags.Ranked (List Value) → Prop) :
    (resolvedStepOutput clock index connection parameters (.query query [])).returnsResult
        permits property ↔
      ∀ result ∈ query.possibleResults (Resolved.EvalContext.bound parameters) (Resolved.sourceRows table),
        property result := by
  have faultless := calm.faultless_nil connection parameters (rows := Resolved.sourceRows table)
  rw [Connection.queryContext_calm _ parameters query [] calm] at faultless
  have context : Resolved.EvalContext.statement parameters connection.state.database [] =
      Resolved.EvalContext.bound parameters := by
    rw [← Connection.queryContext_calm connection parameters query [] calm,
      Connection.queryContext_of_quiet connection parameters query calm.quiet]
  have noOverflowStatement : query.overflowOutcome
      (Resolved.EvalContext.statement parameters connection.state.database []) (Resolved.sourceRows table) =
        some false := by rw [context]; exact noOverflow
  have covered : query.coveredWith [] = true := by
    simp [Resolved.Query.coveredWith_eq, sources, single, Resolved.QuerySource.first_eq,
      Resolved.Source.table_isSubquery]
  have ready := Connection.SelectReady.of_faultless connection parameters calm single
    (Resolved.Query.bindWindow_literal parameters query limitParameter offsetParameter)
    (Resolved.Query.source_first _ query connection.state.database position _ sources present) (by simp)
    faultless noOverflowStatement (by simp [covered])
    (Resolved.Query.nestedAnswer_nil query (connection.queryContext parameters query [])
      connection.state.database none _ (by
        rw [Connection.queryContext_of_quiet connection parameters query calm.quiet, Resolved.EvalContext.bound_eq]
        exact Resolved.EvalContext.plain_aggregates 0))
  rw [resolvedStepOutput_select clock index connection parameters (by simp [statementClock,
    calm.readsClock]) ready listed,
    show connection.queryContextAt 0 parameters query [] = Resolved.EvalContext.bound parameters
      from Connection.queryContext_of_quiet _ _ _ calm.quiet]
  exact query.returnsResult_possible _ _ property

end Belay.Sqlite.Model
