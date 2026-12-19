module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ResolvedStepOutput
public import Belay.Sqlite.Model.Execution.Frame.TwoStateQuerySteps
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Eval.PossibleOn
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import all Belay.Sqlite.Model.Execution.Claims.CounterexampleQueryOutputRowsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.PossibleOutput
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SelectCalmRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StatementOutput
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.Frame.TwoStateQuerySteps
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.RunMessages
import all Belay.Sqlite.Model.Execution.State.SqlCounted
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementCalmLaws
import all Belay.Sqlite.Model.Execution.State.StatementClock
import all Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The output of a simple query statement that reads the initial database (ADR 0017, S6). The calm
rule {name}`Belay.Sqlite.Model.resolvedStepOutput_calm_unordered` reads a statement without an initial database. Here the statement is observed with an
initial database ({name}`Belay.Sqlite.Model.resolvedStepOutput` with {lit}`some initial`): a source of the initial
origin reads it, and the subqueries of the statement read it at every depth. The output has rows when the run is
clean and the one result of the query has a row. -/

namespace Belay.Sqlite.Model

variable {permits : Bags.Ranked (List Value) → Prop}

/-- For every calm query statement observed with an initial database, whose query has source rows
and a bound window, whose run has no window mismatch, no overflow and no fault, whose readiness
check ({name}`Resolved.Query.readinessWith`) does not refuse it, whose meaning covers the statement
({name}`Resolved.Query.coveredWith`) or whose {lit}`DISTINCT` is settled
({name}`Resolved.Query.distinctSettled`), that has no permitted output
({name}`Resolved.Query.permittedOn`), and whose one result has a row, the output of its step has
rows. In plain words: when the model runs the query cleanly and the result is not empty, the
observation sees rows, whatever the other sources are. Assume block dispatch.
Proof sketch: unfold the step; the statement
reads no clock and no unknown counter, the model describes the run (the check does not refuse), the
run is no error, so the output is that of the results SQLite may give for the bound query, which has
rows exactly when its one result has ({name}`Output.hasRows_possibleResults`). -/
theorem resolvedStepOutput_query_hasRows_of_clean_from (index : Nat) (connection : Connection)
    (parameters : List Value) (query bound : Resolved.Query) (subqueries : List Resolved.Query) (initial : Database)
    (source : Resolved.SourceRows) (run : Resolved.QueryRun)
    (calm : (Resolved.Statement.query query subqueries).Calm)
    (branch : query.nestedAnswer subqueries (connection.queryContextFrom parameters query
      subqueries initial) connection.state.database (some initial) (some (source, run)) = none)
    (found : query.source (connection.queryContextFrom parameters query subqueries initial)
      connection.state.database (some initial) = some source)
    (window : query.bindWindow parameters = some bound)
    (ran : query.run (connection.queryContextFrom parameters query subqueries initial) source.rows = run)
    (mismatch : run.mismatch = false) (overflow : run.overflow = false)
    (fault : run.fault = .none)
    (ready : query.readinessWith (connection.queryContextFrom parameters query subqueries initial)
      source run ≠
      .refused)
    (settled : (query.coveredWith subqueries || query.distinctSettled
      (connection.queryContextFrom parameters query subqueries initial) source.rows) = true)
    (listed : query.permittedOn 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries (some initial) = none)
    (results : bound.results (connection.queryContextFrom parameters query subqueries initial) source.rows ≠ []) :
    (resolvedStepOutput none index connection parameters (.query query subqueries)
      (some initial)).hasRows permits = true := by
  have hrun : query.runOn 0 (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries (some initial) = some (source, run) := by
    rw [Resolved.Query.runOn_eq]
    simp only [found, Option.map_some]
    simpa [Connection.queryContextFrom] using ran
  have possible : query.possibleOn 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads) parameters
      connection.state.database subqueries (some initial) =
      some (bound.possibleResults (connection.queryContextFrom parameters query subqueries initial) source.rows) := by
    rw [Resolved.Query.possibleOn_eq, hrun]
    simp [branch, found, window, Connection.queryContextFrom]
  unfold resolvedStepOutput
  simp only [statementClock, calm.readsClock, Bool.false_eq_true, ite_false, calm.firstUnknown]
  simp only [SqlState.statementRun, runStatement, Resolved.Query.described_eq, hrun, branch,
    dispatchedEffect, Resolved.Query.readyWith_eq,
    calm.subqueries_plain, calm.firstUnknown, Option.all_some, Bool.true_and, Option.isNone_none]
  have unrefused : (query.coveredWith subqueries || !query.refusesDistinct
      (Resolved.statementContext 0
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries (some initial)) source.rows run) =
      true := by
    simpa [Resolved.Query.refusesDistinct_eq, fault, Connection.queryContextFrom] using settled
  simp only [show (query.readinessWith _ source run != .refused) = true by simpa using ready,
    unrefused, Bool.and_true]
  unfold Output.ofStep advanceRun advanceWith
  simp only [possibleOutput, queryEffect, mismatch, overflow, fault]
  simp [SqlState.publish, SqlTransition.counted, haltError, possible, listed]
  exact (Output.hasRows_possibleResults _ _ _).mpr results

end Belay.Sqlite.Model
