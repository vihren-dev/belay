module

public import Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
public import Belay.Sqlite.Model.Execution.State.StatementOutput
public import Belay.Sqlite.Model.Query.Eval.PossibleOn
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import Belay.Sqlite.Model.Query.Steps.PermittedOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.OutputResultsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputOnLaws
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.StatementOutput

public section

set_option doc.verso true

/-! The cases of the output of a query (ADR 0017, S4): the first branch of
{name}`Belay.Sqlite.Model.Resolved.Query.outputOn` that applies, by the window mismatch, the
overflow and the failing function of the run of the query over its source rows. -/

namespace Belay.Sqlite.Model

/-- For every statement context and every linked answer selected by dispatch, the query
has the following output.

* An uncertain ending gives an unmodeled output.
* A window mismatch, an overflow, or a failing function gives its primary error code.
* Listed rankings give the output of {name}`Output.ofResults` on that list.
* Without a listing, the permitted output carries the canonical sample groups.

The hypothesis excludes block dispatch. The proof unfolds the effect, the permitted
sample and the listing on the same linked answer. -/
theorem Resolved.Query.outputOn_nested (q : Resolved.Query) (clock : Int) (counts : Counters)
    (ps : List Value) (db : Database) (subs : List Resolved.Query) (answer : Resolved.NestedAnswer)
    (selected : q.nestedAnswer subs (Resolved.statementContext clock counts ps db subs) db none
      (q.runOn clock counts ps db subs) = some answer) :
    q.outputOn clock counts ps db subs = match answer with
      | .refused => Output.unmodeled "the model gives no result for this query"
      | .mismatch => Output.error ExecutionError.datatypeMismatch.primaryCode
      | .overflow => Output.error ExecutionError.integerOverflow.primaryCode
      | .function => Output.error ExecutionError.functionError.primaryCode
      | .rows _ (some rs) => Output.ofResults rs
      | .rows sample none => Output.permitted (Bags.Ranked.canon (sample.groups.map
        Bags.Bag.ofList)) := by
  cases answer with
  | rows sample listing =>
    cases listing <;> simp [Resolved.Query.outputOn, dispatchedEffect, Resolved.Query.permittedOn_eq,
      Resolved.Query.possibleOn_eq, selected]
  | refused =>
    simp [Resolved.Query.outputOn, dispatchedEffect, Resolved.Query.permittedOn_eq,
      Resolved.Query.possibleOn_eq, selected]
  | mismatch | overflow | function =>
    simp [Resolved.Query.outputOn, dispatchedEffect, selected]

/-- For every query and statement data sent to the block evaluator with source rows {lit}`source`
and a bound
window {lit}`bound`, when the run of the query has no window mismatch, no overflow and a function
fault that is not {lean}`Fault.must` (it is {lean}`Fault.none` or {lean}`Fault.may`; this
theorem does not show that the query is ready), and the query has no permitted sample
({name}`Resolved.Query.permittedOn` gives none, for example when the query is listable,
{name}`Resolved.Query.permittedOn_of_listable`), the output of the query
({name}`Resolved.Query.outputOn`) is the output of the results that SQLite may give for the
bound query. Proof sketch: unfold the output; the four conditions take the last branch. -/
theorem Resolved.Query.outputOn_clean (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (source : Resolved.SourceRows) (bound : Resolved.Query)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries) database none
      (query.runOn clock counters parameters database subqueries) = none)
    (found : query.source (Resolved.statementContext clock counters parameters database subqueries) database = some source)
    (window : query.bindWindow parameters = some bound)
    (mismatch : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = false)
    (overflow : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = false)
    (fault : (query.run (Resolved.statementContext clock counters parameters database subqueries)
      source.rows).fault ≠ .must)
    (listed : query.permittedOn clock counters parameters database subqueries = none) :
    query.outputOn clock counters parameters database subqueries =
      Output.ofResults (bound.possibleResults (Resolved.statementContext clock counters parameters database subqueries) source.rows) := by
  unfold Resolved.Query.outputOn
  rw [Resolved.Query.possibleOn_eq]
  simp only [branch, dispatchedEffect, queryEffect]
  rw [Resolved.Query.runOn_eq]
  simp [found, window, mismatch, overflow, fault, listed]

/-- For every block dispatch with source rows, a run with a window mismatch
gives the error of a datatype mismatch. Proof sketch: the first branch of the output. -/
theorem Resolved.Query.outputOn_mismatch (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (source : Resolved.SourceRows)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries) database none
      (query.runOn clock counters parameters database subqueries) = none)
    (found : query.source (Resolved.statementContext clock counters parameters database subqueries) database = some source)
    (mismatch : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = true) :
    query.outputOn clock counters parameters database subqueries =
      Output.error ExecutionError.datatypeMismatch.primaryCode := by
  unfold Resolved.Query.outputOn
  simp only [branch, dispatchedEffect, queryEffect]
  rw [Resolved.Query.runOn_eq]
  simp [found, mismatch]

/-- For every block dispatch with source rows, a run with an overflow and no
window mismatch gives the error of an integer overflow. Proof sketch: the second branch of the
output. -/
theorem Resolved.Query.outputOn_overflow (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (source : Resolved.SourceRows)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries) database none
      (query.runOn clock counters parameters database subqueries) = none)
    (found : query.source (Resolved.statementContext clock counters parameters database subqueries) database = some source)
    (mismatch : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = false)
    (overflow : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = true) :
    query.outputOn clock counters parameters database subqueries =
      Output.error ExecutionError.integerOverflow.primaryCode := by
  unfold Resolved.Query.outputOn
  simp only [branch, dispatchedEffect, queryEffect]
  rw [Resolved.Query.runOn_eq]
  simp [found, mismatch, overflow]

/-- For every block dispatch with source rows, a run with a failing function
and neither a window mismatch nor an overflow gives the error of a function. Proof sketch: the third
branch of the output. -/
theorem Resolved.Query.outputOn_function (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (source : Resolved.SourceRows)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries) database none
      (query.runOn clock counters parameters database subqueries) = none)
    (found : query.source (Resolved.statementContext clock counters parameters database subqueries) database = some source)
    (mismatch : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).mismatch = false)
    (overflow : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).overflow = false)
    (fault : (query.run (Resolved.statementContext clock counters parameters database subqueries) source.rows).fault = .must) :
    query.outputOn clock counters parameters database subqueries =
      Output.error ExecutionError.functionError.primaryCode := by
  unfold Resolved.Query.outputOn
  simp only [branch, dispatchedEffect, queryEffect]
  rw [Resolved.Query.runOn_eq]
  simp [found, mismatch, overflow, fault]

end Belay.Sqlite.Model
