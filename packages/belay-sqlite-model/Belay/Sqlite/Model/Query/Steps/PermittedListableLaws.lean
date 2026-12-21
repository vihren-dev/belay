module

import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedDispatch
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.BlockListable
import all Belay.Sqlite.Model.Query.Steps.BlockListingDistinctLaws
import all Belay.Sqlite.Model.Query.Steps.BlockListingLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.PermittedOutputLaws
import all Belay.Sqlite.Model.Query.Steps.PermittedRun
import all Belay.Sqlite.Model.Query.Steps.RankedRun
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedDispatch
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.SubqueryContext
public import Belay.Sqlite.Model.Query.Steps.BlockListable
public import Belay.Sqlite.Model.Query.Steps.PermittedRun

public section

set_option doc.verso true

/-! Premises under which a query statement has no permitted output
({name}`Belay.Sqlite.Model.Resolved.Query.permittedOn`): the query is listable on each list of
its source rows. A query that is not an aggregate query is listable when its {lit}`DISTINCT` is
certain. -/

namespace Belay.Sqlite.Model

/-- For each context, query that is not an aggregate query, and list of source rows on which the
{lit}`DISTINCT` test of the evaluator ({name}`Resolved.Query.distinctRecordsCertain`) is true:
the query is listable on the rows ({name}`Resolved.Query.listableOn`). A query without
{lit}`DISTINCT` passes the test on all rows. Proof sketch: {name}`Resolved.Query.listableOn`;
the decision of the test of the records step is true without aggregates
({name}`Resolved.recordsCertainOf`). -/
theorem Resolved.Query.listableOn_of_ungrouped {context : Resolved.EvalContext}
    {query : Resolved.Query} {rows : List (List Value)} (aggregate : query.aggregate = false)
    (certain : query.distinctRecordsCertain context rows = true) :
    query.listableOn context rows = true := by
  rw [Resolved.Query.listableOn, certain, Bool.and_true]
  have head : query.headCertain context rows = true :=
    Resolved.recordsCertain_of_not_aggregate aggregate _
  rw [head, Bool.or_true]

/-- For each query statement: if for each source rows {lit}`source` that the sources of the query
give in the context of the statement ({name}`Resolved.statementContext`), the query is listable on
the rows of {lit}`source` ({name}`Resolved.Query.listableOn`), then
{name}`Resolved.Query.permittedOn` gives {lean}`(none : Option (Bags.Ranked (List Value)))`.
When the sources of the query give {lean}`(none : Option Resolved.SourceRows)`, the premise
requires nothing; source rows with no row still need the test on the empty list. A query without aggregates whose
{lit}`DISTINCT` is certain is listable ({name}`Resolved.Query.listableOn_of_ungrouped`). Proof
sketch: with source rows the query is listable over the database
({name}`Resolved.Query.listable`); without them the readiness check refuses. Assume block dispatch.
-/
theorem Resolved.Query.permittedOn_of_listableOn {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (listable : ∀ source, query.source
      (Resolved.statementContext clock counters parameters database subqueries initial) database
        initial = some source →
      query.listableOn
        (Resolved.statementContext clock counters parameters database subqueries initial)
        source.rows = true)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial (query.runOn clock counters parameters database subqueries initial) = none :=
        by rfl) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  unfold Resolved.Query.permittedOn Resolved.Query.readiness Resolved.Query.listable
  simp only [branch]
  cases found : query.source
      (Resolved.statementContext clock counters parameters database subqueries initial) database
        initial with
  | none => simp
  | some source => simp [listable source found]

end Belay.Sqlite.Model
