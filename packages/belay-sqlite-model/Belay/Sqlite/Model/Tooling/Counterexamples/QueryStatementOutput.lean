import Belay.Sqlite.Model.Programs.Scripts.QueryOutputFacts
import Belay.Sqlite.Model.Queries.Evaluation.QueryStatementOutput
import Belay.Sqlite.Model.Tooling.Counterexamples.QueryOutputRows

set_option doc.verso true

/-! Row and error projections of query statement outputs. -/

namespace Belay.Sqlite.Model

/-- For every query statement that reads no clock and no unknown counter, whose source rows
{lit}`source` and bound window {lit}`bound` exist, the output of its step has rows exactly when
all of these hold: the subqueries of the query are plain, the readiness check
({name}`Resolved.Query.readinessWith`) does not refuse the query, the run of the query has no
window mismatch, no overflow and no fault, and the one result of the bound query has a row. The
query must have no permitted output ({name}`Resolved.Query.permittedOn`). Proof sketch:
{name}`resolvedStepOutput_query` and {name}`Resolved.Query.outputOn_hasRows`; a check that does
not refuse gives a fault that is not {lit}`may` ({name}`Resolved.Query.readinessWith_ne_refused`),
and a fault that is neither {lit}`may` nor {lit}`must` is none
({name}`Resolved.Fault.ne_must_iff_none`). -/
theorem resolvedStepOutput_query_hasRows (index : Nat) (connection : Connection) (parameters : List Value)
    (query bound : Resolved.Query) (subqueries : List Resolved.Query) (source : Resolved.SourceRows)
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source (connection.queryContext parameters query subqueries) connection.state.database = some source)
    (window : query.bindWindow parameters = some bound)
    (listed : query.permittedOn 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries = none) :
    (resolvedStepOutput none index connection parameters (.query query subqueries)).hasRows = true ↔
      Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true ∧
        query.readinessWith (connection.queryContext parameters query subqueries) source
          (query.run (connection.queryContext parameters query subqueries) source.rows) ≠ .refused ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).mismatch = false ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).overflow = false ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).fault = .none ∧
        bound.results (connection.queryContext parameters query subqueries) source.rows ≠ [] := by
  rw [resolvedStepOutput_query index connection parameters query subqueries noClock known]
  have hrun := connection.runOn_of_found parameters query subqueries source found
  unfold Resolved.Query.described Resolved.Query.readyWith
  rw [hrun]
  by_cases plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true
  · by_cases ready : query.readinessWith (connection.queryContext parameters query subqueries)
        source (query.run (connection.queryContext parameters query subqueries) source.rows) =
          .refused
    · simp [plain, ready, Output.hasRows]
    · obtain ⟨-, runFault⟩ := Resolved.Query.readinessWith_ne_refused ready
      simp [plain, ready, Resolved.Fault.ne_must_iff_none _ runFault,
        Resolved.Query.outputOn_hasRows _ _ _ _ _ _ _ _ found window listed]
  · simp [plain, Output.hasRows]

/-- For every query statement that reads no clock and no unknown counter, whose source rows
{lit}`source` and bound window {lit}`bound` exist, the output of its step has no rows exactly when
all of these hold: the subqueries of the query are plain, the readiness check
({name}`Resolved.Query.readinessWith`) does not refuse the query, the run of the query has no
window mismatch, no overflow and no fault, and the one result of the bound query has no row. The
query must have no permitted output ({name}`Resolved.Query.permittedOn`). Proof sketch:
{name}`resolvedStepOutput_query` and {name}`Resolved.Query.outputOn_hasNoRows`; a check that does
not refuse gives a fault that is not {lit}`may` ({name}`Resolved.Query.readinessWith_ne_refused`),
and a fault that is neither {lit}`may` nor {lit}`must` is none
({name}`Resolved.Fault.ne_must_iff_none`). -/
theorem resolvedStepOutput_query_hasNoRows (index : Nat) (connection : Connection) (parameters : List Value)
    (query bound : Resolved.Query) (subqueries : List Resolved.Query) (source : Resolved.SourceRows)
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source (connection.queryContext parameters query subqueries) connection.state.database = some source)
    (window : query.bindWindow parameters = some bound)
    (listed : query.permittedOn 0
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries = none) :
    (resolvedStepOutput none index connection parameters (.query query subqueries)).hasNoRows = true ↔
      Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true ∧
        query.readinessWith (connection.queryContext parameters query subqueries) source
          (query.run (connection.queryContext parameters query subqueries) source.rows) ≠ .refused ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).mismatch = false ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).overflow = false ∧
        (query.run (connection.queryContext parameters query subqueries) source.rows).fault = .none ∧
        bound.results (connection.queryContext parameters query subqueries) source.rows = [] := by
  rw [resolvedStepOutput_query index connection parameters query subqueries noClock known]
  have hrun := connection.runOn_of_found parameters query subqueries source found
  unfold Resolved.Query.described Resolved.Query.readyWith
  rw [hrun]
  by_cases plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true
  · by_cases ready : query.readinessWith (connection.queryContext parameters query subqueries)
        source (query.run (connection.queryContext parameters query subqueries) source.rows) =
          .refused
    · simp [plain, ready, Output.hasNoRows]
    · obtain ⟨-, runFault⟩ := Resolved.Query.readinessWith_ne_refused ready
      simp [plain, ready, Resolved.Fault.ne_must_iff_none _ runFault,
        Resolved.Query.outputOn_hasNoRows _ _ _ _ _ _ _ _ found window listed]
  · simp [plain, Output.hasNoRows]

end Belay.Sqlite.Model
