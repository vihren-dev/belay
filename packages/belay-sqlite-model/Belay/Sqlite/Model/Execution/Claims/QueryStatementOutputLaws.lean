module

public import Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ResolvedStepOutput
public import Belay.Sqlite.Model.Execution.State.StatementClock
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputRowsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementClock

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every query statement that reads no clock and no unknown counter, whose source rows
{lit}`source` exist, the output of its step is an error exactly when all of these hold: the
subqueries of the query are plain, the readiness check ({name}`Resolved.Query.readinessWith`) does
not refuse the query, the meaning covers the statement ({name}`Resolved.Query.coveredWith`) or its
{lit}`DISTINCT` is not refused ({name}`Resolved.Query.refusesDistinct`), and the run has a window
mismatch, an overflow or a failing function. Assume block dispatch.
Proof sketch: {name}`resolvedStepOutput_query` and
{name}`Resolved.Query.outputOn_isError`; an output that is {name}`Output.unmodeled` is no error. -/
theorem resolvedStepOutput_query_isError (index : Nat) (connection : Connection) (parameters : List Value)
    (query : Resolved.Query) (subqueries : List Resolved.Query) (source : Resolved.SourceRows)
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (branch : query.nestedAnswer subqueries (connection.queryContext parameters query subqueries)
      connection.state.database none (query.runOn 0
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries) = none)
    (found : query.source (connection.queryContext parameters query subqueries) connection.state.database = some source) :
    (resolvedStepOutput none index connection parameters (.query query subqueries)).isError = true ↔
      Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true ∧
        query.readinessWith (connection.queryContext parameters query subqueries) source
          (query.run (connection.queryContext parameters query subqueries) source.rows) ≠ .refused ∧
        (query.coveredWith subqueries ||
          !query.refusesDistinct (connection.queryContext parameters query subqueries) source.rows
            (query.run (connection.queryContext parameters query subqueries) source.rows)) = true ∧
        ((query.run (connection.queryContext parameters query subqueries) source.rows).mismatch = true ∨
        (query.run (connection.queryContext parameters query subqueries) source.rows).overflow = true ∨
        (query.run (connection.queryContext parameters query subqueries) source.rows).fault = .must) := by
  rw [resolvedStepOutput_query index connection parameters query subqueries noClock known]
  have hrun := connection.runOn_of_found parameters query subqueries source found
  simp only [Resolved.Query.described_eq, branch, Resolved.Query.readyWith_eq]
  rw [hrun]
  by_cases plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true
  · by_cases ready : query.readinessWith (connection.queryContext parameters query subqueries)
        source (query.run (connection.queryContext parameters query subqueries) source.rows) =
          .refused
    · simp [plain, ready, Output.isError]
    · have context : Resolved.statementContext 0
          (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
          parameters connection.state.database subqueries =
          connection.queryContext parameters query subqueries := rfl
      rw [context]
      by_cases settled : (query.coveredWith subqueries ||
          !query.refusesDistinct (connection.queryContext parameters query subqueries) source.rows
            (query.run (connection.queryContext parameters query subqueries) source.rows)) = true
      · simp only [Bool.or_eq_true, Bool.not_eq_true'] at settled
        simp [plain, ready, settled, Resolved.Query.outputOn_isError _ _ _ _ _ _ _ branch found]
      · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at settled
        simp [plain, ready, settled, Output.isError]
  · simp [plain, Output.isError]

end Belay.Sqlite.Model
