module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
public import Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ResolvedStepOutput
public import Belay.Sqlite.Model.Execution.State.StatementClock
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import all Belay.Sqlite.Model.Execution.Claims.CounterexampleQueryOutputRowsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.RunOnFoundLaws
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementClock

public section

set_option doc.verso true

/-! Row and error projections of query statement outputs. -/

namespace Belay.Sqlite.Model

variable {permits : Bags.Ranked (List Value) → Prop}

/-- For every query statement that reads no clock and no unknown counter, whose source rows
{lit}`source` and bound window {lit}`bound` exist, the output of its step has rows exactly when
all of these hold: the subqueries of the query are plain, the readiness check
({name}`Resolved.Query.readinessWith`) does not refuse the query, the meaning covers the
statement ({name}`Resolved.Query.coveredWith`) or its {lit}`DISTINCT` is settled
({name}`Resolved.Query.distinctSettled`), the run of the query has no window mismatch, no overflow
and no fault, and the one result of the bound query has a row. The
query must have no permitted output ({name}`Resolved.Query.permittedOn`). Assume block dispatch.
Proof sketch:
{name}`resolvedStepOutput_query` and {name}`Resolved.Query.outputOn_hasRows`; a check that does
not refuse gives a fault that is not {lit}`may` ({name}`Resolved.Query.readinessWith_ne_refused`);
a case split on the fault of the run then decides the test of
{name}`Resolved.Query.refusesDistinct`. -/
theorem resolvedStepOutput_query_hasRows (index : Nat) (connection : Connection) (parameters : List Value)
    (query bound : Resolved.Query) (subqueries : List Resolved.Query) (source : Resolved.SourceRows)
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (branch : query.nestedAnswer subqueries (connection.queryContext parameters query subqueries)
      connection.state.database none (query.runOn 0
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries) = none)
    (found : query.source (connection.queryContext parameters query subqueries) connection.state.database = some source)
    (window : query.bindWindow parameters = some bound)
    (listed : query.permittedOn 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries = none) :
    (resolvedStepOutput none index connection parameters (.query query subqueries)).hasRows
        permits = true ↔
      Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true ∧
        query.readinessWith (connection.queryContext parameters query subqueries) source
          (query.run (connection.queryContext parameters query subqueries) source.rows) ≠ .refused ∧
        (query.coveredWith subqueries ||
          query.distinctSettled (connection.queryContext parameters query subqueries) source.rows) =
            true ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).mismatch = false ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).overflow = false ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).fault = .none ∧
        bound.results (connection.queryContext parameters query subqueries) source.rows ≠ [] := by
  rw [resolvedStepOutput_query index connection parameters query subqueries noClock known]
  have hrun := connection.runOn_of_found parameters query subqueries source found
  simp only [Resolved.Query.described_eq, branch, Resolved.Query.readyWith_eq]
  rw [hrun]
  have context : Resolved.statementContext 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries =
      connection.queryContext parameters query subqueries := rfl
  by_cases plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true
  · by_cases ready : query.readinessWith (connection.queryContext parameters query subqueries)
        source (query.run (connection.queryContext parameters query subqueries) source.rows) =
          .refused
    · simp [plain, ready, Output.hasRows_iff_returnsResult, Output.returnsResult]
    · obtain ⟨-, runFault⟩ := Resolved.Query.readinessWith_ne_refused ready
      rw [context]
      have unmodeled : (Output.unmodeled unmodeledHere).hasRows permits = false := rfl
      by_cases settled : (query.coveredWith subqueries ||
          query.distinctSettled (connection.queryContext parameters query subqueries) source.rows) =
            true
      all_goals cases fault : (query.run (connection.queryContext parameters query subqueries)
          source.rows).fault
      all_goals first
        | exact absurd fault runFault
        | simp_all [Resolved.Query.refusesDistinct_eq,
            Resolved.Query.outputOn_hasRows _ _ _ _ _ _ _ _ branch found window listed]
  · simp [plain, Output.hasRows_iff_returnsResult, Output.returnsResult]

/-- For every query statement that reads no clock and no unknown counter, whose source rows
{lit}`source` and bound window {lit}`bound` exist, the output of its step has no rows exactly when
all of these hold: the subqueries of the query are plain, the readiness check
({name}`Resolved.Query.readinessWith`) does not refuse the query, the meaning covers the
statement ({name}`Resolved.Query.coveredWith`) or its {lit}`DISTINCT` is settled
({name}`Resolved.Query.distinctSettled`), the run of the query has no window mismatch, no overflow
and no fault, and the one result of the bound query has no row. The
query must have no permitted output ({name}`Resolved.Query.permittedOn`). Assume block dispatch.
Proof sketch:
{name}`resolvedStepOutput_query` and {name}`Resolved.Query.outputOn_hasNoRows`; a check that does
not refuse gives a fault that is not {lit}`may` ({name}`Resolved.Query.readinessWith_ne_refused`);
a case split on the fault of the run then decides the test of
{name}`Resolved.Query.refusesDistinct`. -/
theorem resolvedStepOutput_query_hasNoRows (index : Nat) (connection : Connection) (parameters : List Value)
    (query bound : Resolved.Query) (subqueries : List Resolved.Query) (source : Resolved.SourceRows)
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (branch : query.nestedAnswer subqueries (connection.queryContext parameters query subqueries)
      connection.state.database none (query.runOn 0
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries) = none)
    (found : query.source (connection.queryContext parameters query subqueries) connection.state.database = some source)
    (window : query.bindWindow parameters = some bound)
    (listed : query.permittedOn 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries = none) :
    (resolvedStepOutput none index connection parameters (.query query subqueries)).hasNoRows
        permits = true ↔
      Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true ∧
        query.readinessWith (connection.queryContext parameters query subqueries) source
          (query.run (connection.queryContext parameters query subqueries) source.rows) ≠ .refused ∧
        (query.coveredWith subqueries ||
          query.distinctSettled (connection.queryContext parameters query subqueries) source.rows) =
            true ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).mismatch = false ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).overflow = false ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).fault = .none ∧
        bound.results (connection.queryContext parameters query subqueries) source.rows = [] := by
  rw [resolvedStepOutput_query index connection parameters query subqueries noClock known]
  have hrun := connection.runOn_of_found parameters query subqueries source found
  simp only [Resolved.Query.described_eq, branch, Resolved.Query.readyWith_eq]
  rw [hrun]
  have context : Resolved.statementContext 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries =
      connection.queryContext parameters query subqueries := rfl
  by_cases plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true
  · by_cases ready : query.readinessWith (connection.queryContext parameters query subqueries)
        source (query.run (connection.queryContext parameters query subqueries) source.rows) =
          .refused
    · simp [plain, ready, Output.hasNoRows_iff_returnsResult, Output.returnsResult]
    · obtain ⟨-, runFault⟩ := Resolved.Query.readinessWith_ne_refused ready
      rw [context]
      have unmodeled : (Output.unmodeled unmodeledHere).hasNoRows permits = false := rfl
      by_cases settled : (query.coveredWith subqueries ||
          query.distinctSettled (connection.queryContext parameters query subqueries) source.rows) =
            true
      all_goals cases fault : (query.run (connection.queryContext parameters query subqueries)
          source.rows).fault
      all_goals first
        | exact absurd fault runFault
        | simp_all [Resolved.Query.refusesDistinct_eq,
            Resolved.Query.outputOn_hasNoRows _ _ _ _ _ _ _ _ branch found window listed]
  · simp [plain, Output.hasNoRows_iff_returnsResult, Output.returnsResult]

end Belay.Sqlite.Model
