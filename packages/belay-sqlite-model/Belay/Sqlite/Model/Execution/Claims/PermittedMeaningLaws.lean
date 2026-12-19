module

public import Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Execution.Claims.PermittedSampleLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.ScriptPermits
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.RunMessages
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The results that a step with the output {lit}`Output.permitted` permits
({lit}`runScriptPermits`, ADR 0035 D9 (p2)) are the results that the meaning of its resolved
statement permits. For a query, these are the canonical forms of the results that the meaning of
the query permits ({lit}`Resolved.Query.meaning`). A proof about such a step thus continues with
goals over the meaning. -/

namespace Belay.Sqlite.Model

/-- For each context, clock, index, connection, statement, values, resolved statement, state
after resolution, clock value and ranked result {lit}`result`: if

* the output of the step ({name}`runScriptStep`) is a permitted result
  ({name}`Output.isPermitted`),
* the statement resolves to the resolved statement on the connection, and
* the clock of the resolved statement at the index is the clock value ({name}`statementClock`),

then the step permits {lit}`result` ({name}`runScriptPermits`) exactly when the meaning of the
resolved statement permits it at the clock value, with the counters and the database of the
connection ({name}`Resolved.Statement.MeaningPermits`). Proof sketch: the output of the step is
the output of the resolved statement ({name}`runScriptStep_output`); a permitted output shows
that each counter that the statement reads is known and that the run is ready, so
{name}`runScriptStepWith` reaches the meaning. -/
theorem runScriptPermits_iff_meaningPermits {context : ResolveContext} {clock : Option Clock}
    {index : Nat} {connection : Connection} {statement : Syntax.Statement}
    {parameters : List Value} {resolvedStatement : Resolved.Statement} {after : ResolveState}
    {value : Int}
    (permitted : (runScriptStep context clock index connection statement
      parameters).output.isPermitted = true)
    (resolved : resolveStatement context connection.resolveState statement =
      .ok (resolvedStatement, after))
    (clocked : statementClock clock index resolvedStatement = some value)
    (result : Bags.Ranked (List Value)) :
    runScriptPermits context clock index connection statement parameters result ↔
      resolvedStatement.MeaningPermits value connection.state.counters parameters
        connection.state.database result := by
  obtain ⟨next, others, sample, step⟩ : ∃ next others sample,
      runScriptStep context clock index connection statement parameters =
        .continued (.permitted sample) next others := by
    revert permitted
    cases runScriptStep context clock index connection statement parameters with
    | ended _ => simp [RunStep.output, Output.isPermitted]
    | continued out next others =>
      cases out <;> simp [RunStep.output, Output.isPermitted]
  have shown := runScriptStep_output context clock index connection statement parameters
  rw [step, resolved] at shown
  unfold runScriptPermits
  rw [step]
  unfold runScriptStepWith
  rw [resolved]
  simp only [RunStep.output] at shown ⊢
  unfold resolvedStepOutput at shown
  rw [clocked] at shown ⊢
  simp only at shown ⊢
  cases known : connection.state.counters.firstUnknown resolvedStatement.counterReads with
  | some _ => rw [known] at shown; cases shown
  | none =>
    rw [known] at shown
    simp only at shown ⊢
    split
    · rename_i notReady
      simp only [notReady, ↓reduceIte] at shown
      cases shown
    · exact Iff.rfl

/-- For each context, clock, index, connection, statement, values, query with its subqueries,
state after resolution, clock value and ranked result {lit}`result`: if the output of the step
is a permitted result ({name}`Output.isPermitted`), the statement resolves to the query, and the
clock of the statement at the index is the clock value ({name}`statementClock`), then the step
permits {lit}`result` ({name}`runScriptPermits`) exactly when the meaning of the query
({name}`Resolved.Query.meaning`) in the context of the statement
({name}`Resolved.statementContext`, with the counters that the statement reads) on the database
of the connection permits a ranked result whose canonical form ({name}`Bags.Ranked.canon`) is
{lit}`result`. Proof sketch: {name}`runScriptPermits_iff_meaningPermits` and the query case of
{name}`Resolved.Statement.MeaningPermits`. -/
theorem runScriptPermits_query_iff {context : ResolveContext} {clock : Option Clock}
    {index : Nat} {connection : Connection} {statement : Syntax.Statement}
    {parameters : List Value} {query : Resolved.Query} {subqueries : List Resolved.Query}
    {after : ResolveState} {value : Int}
    (permitted : (runScriptStep context clock index connection statement
      parameters).output.isPermitted = true)
    (resolved : resolveStatement context connection.resolveState statement =
      .ok (.query query subqueries, after))
    (clocked : statementClock clock index (.query query subqueries) = some value)
    (result : Bags.Ranked (List Value)) :
    runScriptPermits context clock index connection statement parameters result ↔
      ∃ meant, query.meaning (Resolved.statementContext value
          (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
          parameters connection.state.database subqueries none)
        connection.state.database none subqueries meant ∧ meant.canon = result :=
  runScriptPermits_iff_meaningPermits permitted resolved clocked result

end Belay.Sqlite.Model
