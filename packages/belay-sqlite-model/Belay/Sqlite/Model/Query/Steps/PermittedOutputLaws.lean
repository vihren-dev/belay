module

public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedDispatch
public import Belay.Sqlite.Model.Query.Eval.PossibleOn
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Eval.SubqueryContext
public import Belay.Sqlite.Model.Query.Steps.BlockListable
public import Belay.Sqlite.Model.Query.Steps.GroupCertain
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
public import Belay.Sqlite.Model.Query.Steps.RankedRun
public import Belay.Sqlite.Model.Query.Steps.SourceAgreementLaws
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
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.NestedAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.PermittedRun
import all Belay.Sqlite.Model.Query.Steps.PermittedSoundLaws
import all Belay.Sqlite.Model.Query.Steps.RankedRun
import all Belay.Sqlite.Model.Query.Steps.SourceAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind

public section

set_option doc.verso true

/-! How coverage and readiness constrain the permitted ranking. -/

namespace Belay.Sqlite.Model
open Bags

/-- For each query statement whose query is listable ({name}`Resolved.Query.listable`) in the
context of the statement: {name}`Resolved.Query.permittedOn` gives
{lean}`(none : Option (Ranked (List Value)))`. Assume block dispatch. -/
theorem Resolved.Query.permittedOn_of_listable {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (listable : query.listable
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial = true)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial (query.runOn clock counters parameters database subqueries initial) = none :=
        by rfl) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  simp [Resolved.Query.permittedOn, branch, listable]

/-- For each query statement that the meaning does not cover ({name}`Resolved.Query.coveredWith` is
false), for example a compound query: {name}`Resolved.Query.permittedOn` gives
{lean}`(none : Option (Ranked (List Value)))`. Assume block dispatch. -/
theorem Resolved.Query.permittedOn_of_not_covered {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (uncovered : query.coveredWith subqueries = false)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial (query.runOn clock counters parameters database subqueries initial) = none :=
        by rfl) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  simp [Resolved.Query.permittedOn, branch, uncovered]

/-- For each context and query that is not an aggregate query ({name}`Resolved.Query.aggregate`
is false), the records on every list of kept rows are certain. Proof sketch: the evaluator maps
each row to one record without consulting a group certificate. -/
theorem Resolved.recordsCertain_of_not_aggregate {context : Resolved.EvalContext}
    {query : Resolved.Query} (aggregate : query.aggregate = false) (rows : List (List Value)) :
    Resolved.recordsCertain context query rows = true := by
  unfold Resolved.recordsCertain
  rw [aggregate]
  rfl

/-- For each context, query that is not an aggregate query and has no {lit}`DISTINCT`, and each
list of source rows: the query is listable on the rows ({name}`Resolved.Query.listableOn`).
Proof sketch: the records step and the {lit}`DISTINCT` step of such a query do not choose. -/
theorem Resolved.Query.listableOn_of_plain {context : Resolved.EvalContext} {query : Resolved.Query}
    (aggregate : query.aggregate = false) (distinct : query.distinct = none)
    (rows : List (List Value)) : query.listableOn context rows = true := by
  have records : Resolved.recordsCertain context query (Resolved.filtered context query rows) =
      true := Resolved.recordsCertain_of_not_aggregate aggregate _
  unfold Resolved.Query.listableOn Resolved.Query.headCertain Resolved.Query.distinctRecordsCertain
  rw [records, distinct]
  exact Bool.or_true _

/-- For each query statement whose query is not an aggregate query and has no {lit}`DISTINCT`:
{name}`Resolved.Query.permittedOn` gives {lean}`(none : Option (Ranked (List Value)))`.
Assume block dispatch. Proof sketch: with source rows the query is listable
({name}`Resolved.Query.listableOn_of_plain`); without source rows the readiness check refuses. -/
theorem Resolved.Query.permittedOn_of_plain {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (aggregate : query.aggregate = false) (distinct : query.distinct = none)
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
  | some source => simp [Resolved.Query.listableOn_of_plain aggregate distinct]

/-- For each query statement on which the readiness check ({name}`Resolved.Query.readiness`) in
the context of the statement does not give {name}`Resolved.Readiness.noneFails`:
{name}`Resolved.Query.permittedOn` gives {lean}`(none : Option (Ranked (List Value)))`.
Assume block dispatch. -/
theorem Resolved.Query.permittedOn_of_not_noneFails {query : Resolved.Query} {clock : Int}
    {counters : Counters} {parameters : List Value} {database : Database}
    {subqueries : List Resolved.Query} {initial : Option Database}
    (failing : query.readiness
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial ≠ .noneFails)
    (branch : query.nestedAnswer subqueries
      (Resolved.statementContext clock counters parameters database subqueries initial)
      database initial (query.runOn clock counters parameters database subqueries initial) = none :=
        by rfl) :
    query.permittedOn clock counters parameters database subqueries initial = none := by
  simp [Resolved.Query.permittedOn, branch, failing]

/-- For each query, clock value, counters, values, two databases, subqueries and two optional
initial databases: if the query and each subquery agree on their sources
({name}`Resolved.Query.Agrees`), {name}`Resolved.Query.permittedOn` gives the same answer on both.
Proof sketch: the context ({name}`Resolved.statementContext_agrees`) and the source rows
({name}`Resolved.Query.source_agrees`) are the same, and nothing else reads the databases. -/
theorem Resolved.Query.permittedOn_agrees (query : Resolved.Query) (clock : Int)
    (counters : Counters) (parameters : List Value) (first second : Database)
    (subqueries : List Resolved.Query) (before after : Option Database)
    (own : Resolved.Query.Agrees first second before after query)
    (nested : ∀ other ∈ subqueries, Resolved.Query.Agrees first second before after other) :
    query.permittedOn clock counters parameters first subqueries before =
      query.permittedOn clock counters parameters second subqueries after := by
  unfold Resolved.Query.permittedOn Resolved.Query.readiness Resolved.Query.listable
  simp only [Resolved.statementContext_agrees clock counters parameters first second subqueries
    before after nested, query.runOn_agrees clock counters parameters first second subqueries
      before after own nested, query.nestedAnswer_agrees subqueries _ own nested,
    Resolved.Query.source_agrees _ first second before after query own]
/-- Run a query by mapping its evaluator over the selected source.
Proof sketch: unfold the query operation at the supplied inputs. -/
theorem Resolved.Query.runOn_eq (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database) :
    query.runOn clock counters parameters database subqueries initial =
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  (query.source context database initial).map fun source => (source, query.run context source.rows) := by rfl

/-- Possible rankings use a nested listing when present and otherwise evaluate the bound query.
Proof sketch: unfold the query operation at the supplied inputs. -/
theorem Resolved.Query.possibleOn_eq (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database) :
    query.possibleOn clock counters parameters database subqueries initial =
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  let ran := query.runOn clock counters parameters database subqueries initial
  match query.nestedAnswer subqueries context database initial ran with
  | some (.rows _ (some rankings)) => some rankings
  | some .refused | some .overflow | some .mismatch | some .function
  | some (.rows _ none) => none
  | none => (query.source context database initial).bind fun source =>
      (query.bindWindow parameters).map fun bound => bound.possibleResults context source.rows := by rfl

/-- A permitted sample comes from the nested answer or a covered, safe, unlistable block.
Proof sketch: unfold the query operation at the supplied inputs. -/
theorem Resolved.Query.permittedOn_eq (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database) :
    query.permittedOn clock counters parameters database subqueries initial =
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  let ran := query.runOn clock counters parameters database subqueries initial
  match query.nestedAnswer subqueries context database initial ran with
  | some (.rows sample none) => some (Ranked.canon (sample.groups.map Bag.ofList))
  | some .refused | some .overflow | some .mismatch | some .function
  | some (.rows _ (some _)) => none
  | none =>
    if query.coveredWith subqueries && query.readiness context database initial == .noneFails &&
        !query.listable context database initial then
      (query.source context database initial).map fun src =>
        (query.rankedRun context src.rows {}).canon
    else none := by rfl

end Belay.Sqlite.Model
