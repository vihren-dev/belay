module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.SelectExecutionRuleLaws
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws
import all Belay.Sqlite.Model.Execution.Claims.CounterexampleRowsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputCasesLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SelectExecutionRuleLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Execution rule: for every clock, index, connection, values and query statement that the step
runs at a clock value ({name}`statementClock`) and that is ready there
({name}`Connection.SelectReady`) with source rows {lit}`source` and bound query {lit}`bound`, and
that has no permitted output ({name}`Resolved.Query.permittedOn`), the output of the step
({name}`resolvedStepOutput`) is {name}`Output.ofResults` of every result that the model permits
for {lit}`bound` over the source rows. A listable query ({name}`Resolved.Query.listable`) has no
permitted output ({name}`Resolved.Query.permittedOn_of_listable`). Proof sketch:
{name}`resolvedStepOutput_query_at`; the readiness gives {name}`Resolved.Query.described`, and
{name}`Resolved.Query.outputOn_clean` the output. -/
theorem resolvedStepOutput_select (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) {query : Resolved.Query} {subqueries : List Resolved.Query} {value : Int}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (ready : connection.SelectReady value parameters query subqueries source bound)
    (listed : query.permittedOn value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries = none) :
    resolvedStepOutput clock index connection parameters (.query query subqueries) =
      Output.ofResults (bound.possibleResults (connection.queryContextAt value parameters query subqueries) source.rows) := by
  rw [resolvedStepOutput_query_at clock index connection parameters query subqueries clocked ready.known]
  have described : query.described value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads) parameters
      connection.state.database subqueries = true := by
    have noneFails := ready.readiness
    simp only [Resolved.Query.readiness_eq, ready.found, Resolved.Query.readinessOn_eq] at noneFails
    rw [Resolved.Query.described_eq]
    dsimp only
    rw [ready.dispatch]
    rw [Resolved.Query.readyWith_eq]
    simp only [Resolved.Query.runOn_eq]
    rw [ready.found]
    have settled := ready.settled
    have fault := ready.fault
    simp [ready.plain, noneFails, Resolved.Query.refusesDistinct_eq, fault, settled]
  simp only [described, ite_true]
  exact Resolved.Query.outputOn_clean query value _ parameters connection.state.database subqueries source bound
    ready.dispatch ready.found ready.window ready.mismatch ready.overflow
    (by rw [ready.fault]; decide) listed

/-- Unordered execution rule: for every clock, index, connection, values and query statement that
is ready ({name}`Connection.SelectReady`) at its clock value with source rows {lit}`source` and a
bound query {lit}`bound` without {lit}`ORDER BY`, {lit}`OFFSET` and {lit}`LIMIT`, and without a
permitted output ({name}`Resolved.Query.permittedOn`), the output of the step is the rows of
{lit}`bound` over the source rows as one bag ({name}`Output.bag`). Proof sketch:
{name}`resolvedStepOutput_select` with the one permitted result
({name}`Resolved.Query.possibleResults_unordered`, {name}`Output.ofResults_singleton`), which is
already in canonical form ({name}`Bags.Ranked.canon_canon`). -/
theorem resolvedStepOutput_select_unordered (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) {query : Resolved.Query} {subqueries : List Resolved.Query} {value : Int}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (ready : connection.SelectReady value parameters query subqueries source bound)
    (listed : query.permittedOn value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries = none)
    (unordered : bound.orderBy = []) (noOffset : bound.offset = 0) (noLimit : bound.limit = none) :
    resolvedStepOutput clock index connection parameters (.query query subqueries) =
      Output.bag (bound.results (connection.queryContextAt value parameters query subqueries)
        source.rows) := by
  rw [resolvedStepOutput_select clock index connection parameters clocked ready listed,
    Resolved.Query.possibleResults_unordered _ unordered noOffset noLimit, Output.ofResults_singleton,
    Bags.Ranked.canon_canon]
  rfl

/-- For every query with known clock and counters, if dispatch refuses the query, the step
gives an unmodeled output. Proof sketch: select the refusal branch of
{name}`resolvedStepOutput_query_at`. -/
theorem resolvedStepOutput_select_unready (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) {query : Resolved.Query} {subqueries : List Resolved.Query} {value : Int}
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (unready : query.described value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries = false) :
    resolvedStepOutput clock index connection parameters (.query query subqueries) =
      .unmodeled unmodeledHere := by
  simp [resolvedStepOutput_query_at clock index connection parameters query subqueries clocked
    known,
    unready]

/-- For each query sent to the block evaluator with source rows, dispatch refuses it if a
subquery has a fallible call, the block refuses its ending, or an uncovered DISTINCT is
uncertain. Proof sketch: expand the block readiness check on the supplied rows. -/
theorem Connection.select_unready_of_block (connection : Connection)
    (parameters : List Value) {query : Resolved.Query} {subqueries : List Resolved.Query}
    {value : Int} {source : Resolved.SourceRows}
    (branch : query.nestedAnswer subqueries (connection.queryContextAt value parameters query
      subqueries) connection.state.database none (query.runOn value
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries) = none)
    (found : query.source (connection.queryContextAt value parameters query subqueries) connection.state.database =
      some source)
    (unready : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = false ∨
      query.readinessWith (connection.queryContextAt value parameters query subqueries) source
        (query.run (connection.queryContextAt value parameters query subqueries) source.rows) =
          .refused ∨
      query.coveredWith subqueries = false ∧
        query.refusesDistinct (connection.queryContextAt value parameters query subqueries)
          source.rows
          (query.run (connection.queryContextAt value parameters query subqueries) source.rows) =
            true) :
    query.described value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries = false := by
  rw [Resolved.Query.described_eq]
  dsimp only
  rw [branch]
  rw [Resolved.Query.readyWith_eq]
  simp only [Resolved.Query.runOn_eq]
  rw [found]
  rcases unready with reason | reason | ⟨uncovered, refused⟩
  · simp [reason]
  · simp [reason]
  · simp [uncovered, refused]

/-! The execution rule of a SELECT (ADR 0027, D5): the output of the step of a query statement
that the model describes, with no fault and a bound window, is the output of every result that
the model permits ({name}`Belay.Sqlite.Model.Resolved.Query.possibleResults`). Its premises are the
readiness conditions of the step: the source rows, no possible fault of the source or of a
nested subquery, and a run without mismatch, overflow or fault. A pure-value proof cannot drop
them: {name}`Belay.Sqlite.Model.Resolved.Query.outputOn_clean` alone permits a possible fault. -/

variable {permits : Bags.Ranked (List Value) → Prop}

/-- For every bound query, context, rows and property of a ranked result: the output of the
results that the query permits ({name}`Output.ofResults`) returns a result with the property
({name}`Output.returnsResult`) exactly when every result that the query permits has the property.
Proof sketch: {name}`Output.returnsResult_ofResults`; the query permits at least one result
({name}`Resolved.Query.possibleResults_ne_nil`), and each result is in canonical form
({name}`Resolved.Query.canon_of_mem_possibleResults`). -/
theorem Resolved.Query.returnsResult_possible (bound : Resolved.Query) (context : Resolved.EvalContext)
    (rows : List (List Value)) (property : Bags.Ranked (List Value) → Prop) :
    (Belay.Sqlite.Model.Output.ofResults (bound.possibleResults context rows)).returnsResult
        permits property ↔
      ∀ result ∈ bound.possibleResults context rows, property result := by
  rw [Output.returnsResult_ofResults, and_iff_right (Resolved.Query.possibleResults_ne_nil _ _ _)]
  constructor
  · intro each result member
    have holds := each result member
    rwa [Resolved.Query.canon_of_mem_possibleResults member] at holds
  · intro each result member
    rw [Resolved.Query.canon_of_mem_possibleResults member]
    exact each result member

end Belay.Sqlite.Model
