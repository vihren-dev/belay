module

public import Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
public import Belay.Sqlite.Model.Execution.Dispatch.Step
public import Belay.Sqlite.Model.Execution.Dispatch.StepOutput
public import Belay.Sqlite.Model.Query.Eval.PossibleOn
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import all Belay.Sqlite.Model.Execution.Claims.QueryStepOutputLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.PossibleOutput
import all Belay.Sqlite.Model.Execution.Dispatch.StatementOutput
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlCounted
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The output of a query statement in the terms of its query (ADR 0017, S4): the error that its
run gives, or the output of the results that SQLite may give for it. A query statement that the
model describes gives {lit}`Resolved.Query.outputOn`, and one that it does not describe gives
{name}`Belay.Sqlite.Model.Output.unmodeled`. -/

namespace Belay.Sqlite.Model

/-- The output of a resolved SELECT at the supplied clock, counters, bindings and database.
A linked refusal gives an unmodeled output. A definite linked failure gives its error.
A successful linked answer gives its listed rankings or a permitted sample. For block
dispatch, {name}`queryEffect` selects the error, {name}`Resolved.Query.permittedOn` gives
the sample, or {name}`Resolved.Query.possibleOn` supplies the listing. For example, a
single literal row has one ranking. Use an empty list for a statement without subqueries. -/
def Resolved.Query.outputOn (query : Resolved.Query) (clock : Int) (counters : Counters) (parameters : List Value)
    (database : Database) (subqueries : List Resolved.Query) : Belay.Sqlite.Model.Output :=
  let ran := query.runOn clock counters parameters database subqueries
  let ctx := Resolved.statementContext clock counters parameters database subqueries
  match dispatchedEffect database ran (query.nestedAnswer subqueries ctx database none ran) with
  | .error (failure, _) => Belay.Sqlite.Model.Output.error failure.primaryCode
  | .ok _ =>
    match query.permittedOn clock counters parameters database subqueries with
    | some sample => Belay.Sqlite.Model.Output.permitted sample
    | none => match query.possibleOn clock counters parameters database subqueries with
      | some results => Belay.Sqlite.Model.Output.ofResults results
      | none => Belay.Sqlite.Model.Output.unmodeled "the model gives no result for this query"

/-- For every query, subqueries, clock value, index, values and state, and every run of the statement
whose effect is {name}`dispatchedEffect`, the output of the statement from its run and
its transition ({name}`Output.ofStep`) is the output of the query ({name}`Resolved.Query.outputOn`)
with the counters that the statement reads. Proof sketch: a query changes nothing, so its
transition continues, or halts with the error of its effect ({name}`haltError_failed`); the cases of
the effect are the cases of the output. -/
theorem Output.ofStep_query (query : Resolved.Query) (subqueries : List Resolved.Query) (clock : Int) (index : Nat)
    (parameters : List Value) (state : SqlState) (run : StatementRun)
    (effect : let counts := state.counters.view (Resolved.Statement.query query
      subqueries).counterReads
      let ran := query.runOn clock counts parameters state.database subqueries
      let ctx := Resolved.statementContext clock counts parameters state.database subqueries
      run.effect = dispatchedEffect state.database ran
        (query.nestedAnswer subqueries ctx state.database none ran)) :
    Output.ofStep clock parameters (.query query subqueries) state run
      (advanceRun index (.query query subqueries) state run) =
    query.outputOn clock (state.counters.view (Resolved.Statement.query query subqueries).counterReads) parameters
      state.database subqueries := by
  dsimp only at effect
  unfold Output.ofStep advanceRun advanceWith Resolved.Query.outputOn
  simp only [possibleOutput, effect]
  generalize state.counters.view (Resolved.Statement.query query subqueries).counterReads = counts
  generalize query.runOn clock counts parameters state.database subqueries = ran
  generalize query.nestedAnswer subqueries _ state.database none ran = answer
  cases answer <;> (try (rename_i a; cases a))
  all_goals simp only [dispatchedEffect]
  all_goals try (solve | simp [SqlState.publish, SqlTransition.counted, haltError_failed])
  all_goals try (solve | simp [SqlState.publish, SqlTransition.counted, haltError]; rfl)
  all_goals cases ran with
    | none => simp [queryEffect, SqlState.publish, SqlTransition.counted, haltError]; rfl
    | some pair =>
      obtain ⟨src, r⟩ := pair
      by_cases mm : r.mismatch = true
      · simp [queryEffect, mm, SqlState.publish, SqlTransition.counted, haltError_failed]
      by_cases ov : r.overflow = true
      · simp [queryEffect, mm, ov, SqlState.publish, SqlTransition.counted, haltError_failed]
      by_cases ff : (r.fault == Resolved.Fault.must) = true
      · simp [queryEffect, mm, ov, ff, SqlState.publish, SqlTransition.counted, haltError_failed]
      simp [queryEffect, mm, ov, ff, SqlState.publish, SqlTransition.counted, haltError]
      rfl

end Belay.Sqlite.Model
