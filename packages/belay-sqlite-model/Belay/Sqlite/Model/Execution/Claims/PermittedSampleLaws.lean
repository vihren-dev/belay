module

import Belay.Sqlite.Model.Query.Steps.PermittedOutputLaws -- shake: keep (Verso reference to permittedOn_of_plain)

public import Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Query.Steps.PermittedSoundLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.ScriptPermits
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.PossibleOutput
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StatementOutput
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.RunMessages
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The sample of an output {lit}`Output.permitted` satisfies the predicate of the permitted
results of its step ({lit}`runScriptPermits`, ADR 0035, D9 (p2)): the sample is the canonical form
of a result that the meaning of the query permits. -/

namespace Belay.Sqlite.Model

/-- For each list of ranked results: {name}`Output.ofResults` of the list is not
{name}`Output.permitted`. Proof sketch: each case of the definition gives another constructor. -/
theorem Output.ofResults_isPermitted (results : List (Bags.Ranked (List Value))) :
    (Output.ofResults results).isPermitted = false := by
  unfold Output.ofResults
  split <;> rfl

/-- For each clock value, values, query with its subqueries, state, run, transition and initial
database: if {name}`Resolved.Query.permittedOn` gives no sample for the query on the state, the
output of the statement ({name}`Output.ofStep`) is not {name}`Output.permitted`. Proof sketch:
an error is no permitted result; else the query gives {name}`Output.ofResults` of its possible
results ({name}`Output.ofResults_isPermitted`) or an unmodeled output. -/
theorem Output.ofStep_query_isPermitted {value : Int} {parameters : List Value}
    {query : Resolved.Query} {subqueries : List Resolved.Query} {state : SqlState}
    {run : StatementRun} {transition : SqlTransition} {initial : Option Database}
    (listed : query.permittedOn value
      (state.counters.view (Resolved.Statement.query query subqueries).counterReads) parameters
      state.database subqueries initial = none) :
    (Output.ofStep value parameters (.query query subqueries) state run transition
      initial).isPermitted = false := by
  unfold Output.ofStep
  split <;> try rfl
  dsimp only
  rw [listed]
  dsimp only
  split
  · exact Output.ofResults_isPermitted _
  · rfl

/-- For each clock, index, connection, values, query with its subqueries and initial database:
if {name}`Resolved.Query.permittedOn` gives no sample for the query on the connection at each
clock value, the output of the statement ({name}`resolvedStepOutput`) is not
{name}`Output.permitted`. For example, a query that is not an aggregate query and has no
DISTINCT gives no sample ({name}`Resolved.Query.permittedOn_of_plain`). Proof sketch: an
unmodeled output is no permitted result; else {name}`Output.ofStep_query_isPermitted`. -/
theorem resolvedStepOutput_query_isPermitted {clock : Option Clock} {index : Nat}
    {connection : Connection} {parameters : List Value} {query : Resolved.Query}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (listed : ∀ value, query.permittedOn value
      (connection.state.counters.view (Resolved.Statement.query query subqueries).counterReads)
      parameters connection.state.database subqueries initial = none) :
    (resolvedStepOutput clock index connection parameters (.query query subqueries)
      initial).isPermitted = false := by
  unfold resolvedStepOutput
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split
      · rfl
      · exact Output.ofStep_query_isPermitted (listed _)

/-- For each clock value, values, resolved statement, state, run, transition, initial database and
ranked result {lit}`sample`: when the statement has linked expressions and the output of the statement ({name}`Output.ofStep`) is
{lean}`Output.permitted sample`, the meaning of the statement permits {lit}`sample`
({name}`Resolved.Statement.MeaningPermits`) with the counters and the database of the state.
Proof sketch: only a query that {name}`Resolved.Query.permittedOn` covers gives the output
{name}`Output.permitted`, and {name}`Resolved.Query.permittedOn_sound` gives the result. -/
theorem Output.ofStep_permitted {value : Int} {parameters : List Value}
    {resolved : Resolved.Statement} {state : SqlState} {run : StatementRun}
    {transition : SqlTransition} {initial : Option Database} {sample : Bags.Ranked (List Value)}
    (linked : resolved.ExpressionsLinked)
    (permitted : Output.ofStep value parameters resolved state run transition initial =
      .permitted sample) :
    resolved.MeaningPermits value state.counters parameters state.database sample initial := by
  unfold Output.ofStep at permitted
  split at permitted
  · cases permitted
  all_goals first
    | cases permitted
    | skip
  split at permitted
  · split at permitted
    · rename_i found
      cases permitted
      exact Resolved.Query.permittedOn_sound linked found
    · split at permitted
      · have shape := congrArg Output.isPermitted permitted
        rw [Output.ofResults_isPermitted] at shape
        cases shape
      · cases permitted
  all_goals
    split at permitted
    · split at permitted <;> cases permitted
    · cases permitted

/-- The sample of an output {name}`Output.permitted` is permitted (ADR 0035, D9 (p2)): for each
context, clock, index, connection, statement, values and ranked result {lit}`sample`, if query resolution with an empty list gives an
expression-free root and the output
of the step ({name}`runScriptStep`) is {lean}`Output.permitted sample`, the step permits
{lit}`sample` ({name}`runScriptPermits`).
Proof sketch: the output of the step is the output of the resolved statement
({name}`runScriptStep_output`); follow the steps of {name}`runScriptStepWith` to the run, whose
output gives the meaning ({name}`Output.ofStep_permitted`). -/
theorem runScriptPermits_of_output {context : ResolveContext} {clock : Option Clock}
    {index : Nat} {connection : Connection} {statement : Syntax.Statement}
    {parameters : List Value} {sample : Bags.Ranked (List Value)}
    (linked : ∀ q subs after, resolveStatement context connection.resolveState statement =
      .ok (.query q subs, after) → subs = [] → q.withoutExpressionSubqueries = true)
    (output : (runScriptStep context clock index connection statement parameters).output =
      .permitted sample) :
    runScriptPermits context clock index connection statement parameters sample := by
  have shown := runScriptStep_output context clock index connection statement parameters
  rw [output] at shown
  unfold runScriptPermits
  obtain ⟨next, others, step⟩ : ∃ next others,
      runScriptStep context clock index connection statement parameters =
        .continued (.permitted sample) next others := by
    cases found : runScriptStep context clock index connection statement parameters with
    | ended _ => rw [found] at output; cases output
    | continued out next others =>
      rw [found] at output
      cases output
      exact ⟨next, others, rfl⟩
  rw [step]
  unfold runScriptStepWith
  cases found : resolveStatement context connection.resolveState statement with
  | error _ => rw [found] at shown; cases shown
  | ok pair =>
    obtain ⟨resolved, after⟩ := pair
    rw [found] at shown
    simp only at shown ⊢
    unfold resolvedStepOutput at shown
    cases clocked : statementClock clock index resolved with
    | none => rw [clocked] at shown; cases shown
    | some value =>
      rw [clocked] at shown
      simp only at shown ⊢
      cases known : connection.state.counters.firstUnknown resolved.counterReads with
      | some _ => rw [known] at shown; cases shown
      | none =>
        rw [known] at shown
        simp only at shown ⊢
        split
        · rename_i notReady
          simp only [notReady, ↓reduceIte] at shown
          cases shown
        · rename_i ready
          simp only [ready] at shown
          apply Output.ofStep_permitted _ shown.symm
          cases resolved <;> try trivial
          exact linked _ _ _ found

end Belay.Sqlite.Model
