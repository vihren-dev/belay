module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Query.Eval.TwoStateResultsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputCasesLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Complete query output facts, before projecting row and error observations. -/

namespace Belay.Sqlite.Model

/-- For every clock, index, query statement and connection, and every clock value that the step gives
the statement ({name}`statementClock`), when the statement reads no unknown counter: the output of
its step ({name}`resolvedStepOutput`) is the output of the query ({name}`Resolved.Query.outputOn`)
at that clock value if the model describes the statement ({name}`Resolved.Query.described`), and
{name}`Output.unmodeled` otherwise. The query reads the counters of the statement. Proof sketch:
unfold the step at the clock value; {name}`Output.ofStep_query` gives the output. -/
theorem resolvedStepOutput_query_at (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) (query : Resolved.Query) (subqueries : List Resolved.Query) {value : Int}
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none) :
    resolvedStepOutput clock index connection parameters (.query query subqueries) =
      if query.described value (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
          parameters connection.state.database subqueries then
        query.outputOn value (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
          parameters connection.state.database subqueries
      else .unmodeled unmodeledHere := by
  unfold resolvedStepOutput
  simp only [clocked, known]
  simp only [SqlState.statementRun, runStatement, Option.isNone, known]
  by_cases ready : query.described value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries = true
  · simp only [ready, ite_true]
    exact Output.ofStep_query query subqueries value index parameters connection.state _ rfl
  · simp [ready]

/-- For every query statement, the output of its step in a run without a clock
({name}`resolvedStepOutput`) is, when the statement reads no clock and no unknown counter, the output
of the query ({name}`Resolved.Query.outputOn`) if the model describes the statement
({name}`Resolved.Query.described`) and {name}`Output.unmodeled` otherwise. The query runs at the clock
value 0 with the counters that it reads. Proof sketch: {name}`resolvedStepOutput_query_at`; the clock
value of a statement that reads no clock is 0. -/
theorem resolvedStepOutput_query (index : Nat) (connection : Connection) (parameters : List Value)
    (query : Resolved.Query) (subqueries : List Resolved.Query)
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none) :
    resolvedStepOutput none index connection parameters (.query query subqueries) =
      if query.described 0 (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
          parameters connection.state.database subqueries then
        query.outputOn 0 (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
          parameters connection.state.database subqueries
      else .unmodeled unmodeledHere :=
  resolvedStepOutput_query_at none index connection parameters query subqueries
    (by simp [statementClock, noClock]) known

/-- For each clock-free query with known counters and an existing source, the complete output:
- if a nested subquery has a fallible call ({name}`Resolved.subqueriesPlain`), or the readiness
  check ({name}`Resolved.Query.readinessWith`) refuses the query on its source rows and run, or the
  meaning does not cover the statement ({name}`Resolved.Query.coveredWith`) and refuses its
  {lit}`DISTINCT` ({name}`Resolved.Query.refusesDistinct`), the output is
  {name}`Output.unmodeled`;
- else a datatype mismatch, an overflow and a function failure of the run give their errors, in
  that order;
- else a permitted result ({name}`Resolved.Query.permittedOn`) gives {name}`Output.permitted`;
- else an unbound window gives an unmodeled output, and a bound window gives all its possible
  results.

No source cleanliness or successful window binding is assumed. Assume block dispatch.
Proof sketch: unfold the query
output after substituting the source; split on window binding. -/
theorem resolvedStepOutput_query_source (index : Nat) (connection : Connection) (parameters : List Value)
    (query : Resolved.Query) (subqueries : List Resolved.Query) (source : Resolved.SourceRows)
    (noClock : (Resolved.Statement.query query subqueries).readsClock = false)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (branch : query.nestedAnswer subqueries (connection.queryContext parameters query subqueries)
      connection.state.database none
      (query.runOn 0 (connection.state.counters.view
        (Resolved.Statement.query query subqueries).counterReads) parameters
          connection.state.database
        subqueries) = none)
    (found : query.source (connection.queryContext parameters query subqueries) connection.state.database = some source) :
    let context := connection.queryContext parameters query subqueries
    let run := query.run context source.rows
    resolvedStepOutput none index connection parameters (.query query subqueries) =
      if Resolved.subqueriesPlain (query.nestedSubqueries subqueries) &&
          (query.readinessWith context source run != .refused &&
            (query.coveredWith subqueries || !query.refusesDistinct context source.rows run)) then
        if run.mismatch then .error ExecutionError.datatypeMismatch.primaryCode
        else if run.overflow then .error ExecutionError.integerOverflow.primaryCode
        else if run.fault == .must then .error ExecutionError.functionError.primaryCode
        else match query.permittedOn 0
            (connection.state.counters.view (Resolved.Statement.query query
              subqueries).counterReads)
            parameters connection.state.database subqueries with
          | some sample => .permitted sample
          | none => match query.bindWindow parameters with
            | none => .unmodeled "the model gives no result for this query"
            | some bound => Output.ofResults (bound.possibleResults context source.rows)
      else .unmodeled unmodeledHere := by
  rw [resolvedStepOutput_query index connection parameters query subqueries noClock known]
  unfold Connection.queryContext Connection.queryContextAt at branch found ⊢
  simp only [Resolved.Query.described_eq, Resolved.Query.outputOn, Resolved.Query.possibleOn_eq, branch,
    dispatchedEffect, queryEffect]
  simp only [Resolved.Query.readyWith_eq, Resolved.Query.runOn_eq, found, Option.bind_some,
    Option.map_some, Option.all_some]
  generalize query.run _ source.rows = r
  by_cases mm : r.mismatch = true
  · simp [mm]
  by_cases ov : r.overflow = true
  · simp [mm, ov]
  by_cases ff : (r.fault == Resolved.Fault.must) = true
  · simp [mm, ov, ff]
  cases query.bindWindow parameters <;> simp [mm, ov, ff] <;> rfl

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
