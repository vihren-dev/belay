module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.SelectExecutionRuleLaws
public import Belay.Sqlite.Model.Execution.State.Output
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Eval.StatementContextLaws
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Query.Eval.CompoundRulesLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SelectExecutionRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SelectReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws

public section

set_option doc.verso true

/-! The error rules of a SELECT (ADR 0027, D5): a query statement that the model describes and
whose aggregate overflows in each arrangement of the rows ({lit}`Query.overflowOutcome`) gives the
error {lit}`integer overflow`, and one whose window does not bind to its values
({lit}`Query.bindWindow`) gives the error {lit}`datatype mismatch`, not a result. A proof about the
values of the query cannot drop the error: the value of {lit}`sum` over rows whose sum leaves the
64-bit range is no result of the statement, and a {lit}`LIMIT ?` bound to text that is not a number
gives no rows but an error. -/

namespace Belay.Sqlite.Model

/-- Overflow rule: for every clock, index, connection, values, query that is no compound,
subqueries, source rows {lit}`source` and query {lit}`bound` that the window binds to with the
values, when the step runs the statement at a clock value ({name}`statementClock`), each counter
that it reads is known, the query has the source rows, no nested subquery has a fallible call, the
source does not possibly fail, and {lit}`bound` over the source rows has an aggregate that
overflows in each arrangement of the rows ({name}`Resolved.Query.overflowOutcome` gives
{lean}`some true`) and does not certainly or possibly fail, and the meaning covers the statement
({name}`Resolved.Query.coveredWith`) or {lit}`bound` keeps the same whole records, with their sort
values, for {lit}`DISTINCT` in every order ({name}`Resolved.Query.distinctRecordsCertain`), then
the output of the step ({name}`resolvedStepOutput`) is the
error {lit}`integer overflow`. Assume block dispatch.
Proof sketch: {name}`Resolved.Query.run_single` gives a run with no
mismatch, the overflow ({name}`Resolved.Query.fails_of_overflowOutcome`) and no fault, so the
readiness check gives the error, the model describes the statement
({name}`resolvedStepOutput_query_at`) and its output is the error of the overflow. -/
theorem resolvedStepOutput_select_overflow (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) {query : Resolved.Query} {subqueries : List Resolved.Query} {value : Int}
    {source : Resolved.SourceRows} {bound : Resolved.Query}
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (single : query.compound = none)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source (connection.queryContextAt value parameters query subqueries) connection.state.database =
      some source)
    (plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true)
    (sourceCertain : source.fault ≠ .may)
    (window : query.bindWindow parameters = some bound)
    (overflows : bound.overflowOutcome (connection.queryContextAt value parameters query subqueries)
      source.rows = some true)
    (noMustFail : bound.mustFail (connection.queryContextAt value parameters query subqueries) source.rows = false)
    (noMayFail : bound.mayFail (connection.queryContextAt value parameters query subqueries) source.rows = false)
    (settled : (query.coveredWith subqueries || bound.distinctRecordsCertain
      (connection.queryContextAt value parameters query subqueries) source.rows) = true)
    (branch : query.nestedAnswer subqueries (connection.queryContextAt value parameters query
      subqueries) connection.state.database none (query.runOn value
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries) = none := by rfl) :
    resolvedStepOutput clock index connection parameters (.query query subqueries) =
      .error ExecutionError.integerOverflow.primaryCode := by
  have run := Resolved.Query.run_single (connection.queryContextAt value parameters query subqueries) query
    source.rows single (by simpa using window)
  have overflow : bound.fails (connection.queryContextAt value parameters query subqueries)
    source.rows = true :=
    Resolved.Query.fails_of_overflowOutcome overflows
      (Resolved.BlockCertificate.arrangesGroups_of_valid (Resolved.BlockCertificate.valid_default
        (connection.queryContextAt value parameters query subqueries) bound source.rows))
  rw [noMustFail, noMayFail, overflow] at run
  have sourceNone : source.fault = .none := by
    cases fault : source.fault
    · rfl
    · exact absurd fault sourceCertain
    · exact absurd fault (Resolved.Query.source_fault_ne_must found)
  have overflowOn : query.overflowOn (connection.queryContextAt value parameters query subqueries)
      source.rows = some true := by
    rw [Resolved.Query.overflowOn_of_bound (bound := bound) _ single (by simpa using window)]
    exact overflows
  rw [resolvedStepOutput_query_at clock index connection parameters query subqueries clocked known]
  have settledHere : (query.coveredWith subqueries || query.distinctSettled
      (connection.queryContextAt value parameters query subqueries) source.rows) = true := by
    rw [Resolved.Query.distinctSettled_single
      (context := connection.queryContextAt value parameters query subqueries) source.rows single
      (by simpa using window)]
    exact settled
  simp only [Connection.queryContextAt] at settledHere
  have described : query.described value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads) parameters
      connection.state.database subqueries = true := by
    simp only [Resolved.Query.described_eq, branch, Resolved.Query.readyWith_eq]
    simp only [Resolved.Query.runOn_eq]
    rw [found]
    simp [plain, Resolved.Query.readinessWith_eq, sourceNone, run,
      overflowOn, Resolved.Query.refusesDistinct_eq]
    exact Bool.or_eq_true_iff.mp settledHere
  simp only [described, ite_true]
  rw [Resolved.Query.outputOn_overflow query value
    (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
    parameters connection.state.database subqueries source branch found
    (by rw [run]) (by rw [run])]

/-- Mismatch rule: for every clock, index, connection, values, query that is no compound,
subqueries and source rows {lit}`source`, when the step runs the statement at a clock value
({name}`statementClock`), each counter that it reads is known, the query has the source rows, no
nested subquery has a fallible call, the source does not possibly fail, and the window does not
bind to the values ({name}`Resolved.Query.bindWindow` gives none), and dispatch selects the block
evaluator or reports a nested mismatch, then the output of the step
({name}`resolvedStepOutput`) is the error {lit}`datatype mismatch`. Proof sketch: the run of a query
whose window does not bind is a mismatch without a fault, so the model describes the statement
({name}`resolvedStepOutput_query_at`), and {name}`Resolved.Query.outputOn_mismatch` gives the
error. -/
theorem resolvedStepOutput_select_mismatch (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) {query : Resolved.Query} {subqueries : List Resolved.Query} {value : Int}
    {source : Resolved.SourceRows}
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (single : query.compound = none)
    (known : connection.state.counters.firstUnknown (Resolved.Statement.query query subqueries).counterReads = none)
    (found : query.source (connection.queryContextAt value parameters query subqueries) connection.state.database =
      some source)
    (plain : Resolved.subqueriesPlain (query.nestedSubqueries subqueries) = true)
    (sourceCertain : source.fault ≠ .may)
    (mismatch : query.bindWindow parameters = none)
    (dispatch :
      let answer := query.nestedAnswer subqueries
        (connection.queryContextAt value parameters query subqueries) connection.state.database
        none (query.runOn value
          (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
          parameters connection.state.database subqueries)
      answer = none ∨ answer = some .mismatch := by exact Or.inl rfl) :
    resolvedStepOutput clock index connection parameters (.query query subqueries) =
      .error ExecutionError.datatypeMismatch.primaryCode := by
  rw [resolvedStepOutput_query_at clock index connection parameters query subqueries clocked known]
  have foundAt : query.source (Resolved.statementContext value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads) parameters
      connection.state.database subqueries) connection.state.database = some source := found
  have sourceNone : source.fault = .none := by
    cases fault : source.fault
    · rfl
    · exact absurd fault sourceCertain
    · exact absurd fault (Resolved.Query.source_fault_ne_must found)
  rcases dispatch with branch | nested
  · have window : query.bindWindow (connection.queryContextAt value parameters query subqueries).parameters =
        none := by simpa using mismatch
    have run := Resolved.Query.run_invalid_window _ query source.rows single window
    have settled := Resolved.Query.distinctSettled_invalid_window single window source.rows true
    simp only [Connection.queryContextAt] at run settled branch
    simp only [Resolved.Query.described_eq, Resolved.Query.readyWith_eq, Resolved.Query.outputOn,
      branch, dispatchedEffect, queryEffect]
    simp only [Resolved.Query.runOn_eq, foundAt, Option.map_some]
    simp [plain, sourceNone, Resolved.Query.readinessWith_eq, run, Resolved.Query.refusesDistinct_eq, settled]
  · simp [Resolved.Query.described_eq, Resolved.Query.outputOn, nested, dispatchedEffect]

/-! The readiness of a compound query statement (ADR 0027, D5, phase {lit}`compound`): a calm
statement of a compound query whose window binds is ready ({lit}`Connection.SelectReady`) when
each term ends without a failure for the outer row and each operator keeps certain rows. Its
results are then the rows of the compound ({lit}`Compound.rows`) in an order that the
{lit}`ORDER BY` permits. -/

/-- Compound readiness rule: for every connection, values and calm statement
({name}`Resolved.Statement.Calm`) of the compound {lit}`compound` with subqueries, source rows
{lit}`source` in the context of the statement ({name}`Resolved.EvalContext.statement`) and window
that binds to the query {lit}`bound`, the statement is ready at the clock value 0
({name}`Connection.SelectReady`) when:
- the source does not possibly fail;
- the run of each term of the compound ({name}`Resolved.Compound.terms`) for the first source row
  ends with {lean}`Resolved.RunEnd.done`;
- each operator keeps certain rows ({name}`Resolved.Compound.combined`). Assume block dispatch.
Proof sketch: the compound ends done ({name}`Resolved.Compound.ending_done`), so its run has no
mismatch, no overflow and no fault, and the readiness check gives
{name}`Resolved.Readiness.noneFails`. -/
theorem Connection.SelectReady.of_compound (connection : Connection) (parameters : List Value)
    {query bound : Resolved.Query} {subqueries : List Resolved.Query} {source : Resolved.SourceRows}
    {compound : Resolved.Compound}
    (calm : (Resolved.Statement.query query subqueries).Calm) (shape : query.compound = some compound)
    (found : query.source (Resolved.EvalContext.statement parameters connection.state.database subqueries)
      connection.state.database = some source)
    (sourceCertain : source.fault ≠ .may) (window : query.bindWindow parameters = some bound)
    (done : ∀ index ∈ compound.terms,
      ((Resolved.EvalContext.statement parameters connection.state.database subqueries).subqueries index
        (source.rows.headD [])).ending = .done)
    (certain : (compound.combined (Resolved.EvalContext.statement parameters connection.state.database subqueries)
      (source.rows.headD [])).2 = true)
    (dispatch : query.nestedAnswer subqueries (connection.queryContext parameters query subqueries)
      connection.state.database none (query.runOn 0
        (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
        parameters connection.state.database subqueries) = none := by rfl) :
    connection.SelectReady 0 parameters query subqueries source bound := by
  have context : connection.queryContextAt 0 parameters query subqueries =
      Resolved.EvalContext.statement parameters connection.state.database subqueries :=
    Connection.queryContext_calm connection parameters query subqueries calm
  have ended := Resolved.Compound.ending_done
    (Resolved.EvalContext.statement parameters connection.state.database subqueries) compound
    (source.rows.headD []) (query := query) (by simpa [Resolved.statementContext_parameters] using window) done
  have sourceNone : source.fault = .none := by
    cases fault : source.fault
    · rfl
    · exact absurd fault sourceCertain
    · exact absurd fault (Resolved.Query.source_fault_ne_must found)
  refine ⟨dispatch, calm.firstUnknown _, by rw [context]; exact found, calm.subqueries_plain,
    window, ?_,
    by simp [Resolved.Query.distinctSettled_compound shape]⟩
  rw [context, Resolved.Query.readiness_eq, found]
  exact Resolved.Query.readinessOn_compound shape sourceNone ended certain

end Belay.Sqlite.Model
