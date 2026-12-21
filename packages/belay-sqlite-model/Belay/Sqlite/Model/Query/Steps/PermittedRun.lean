module

import Belay.Sqlite.Model.Query.Calm.QueryReadiness
import Belay.Sqlite.Model.Query.Eval.DatabaseSources
import Belay.Sqlite.Model.Query.Eval.NestedDispatch
import Belay.Sqlite.Model.Query.Eval.SubqueryContext
import Belay.Sqlite.Model.Query.Steps.BlockListable
import Belay.Sqlite.Model.Query.Steps.RankedRun
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Sample results for SELECT statements with more than one permitted ranking. -/

namespace Belay.Sqlite.Model

open Belay.Sqlite.Model.Bags

/-- The sample ranking of a statement with a permitted output.
For a linked result without a listing, use the canonical groups of the nested sample.
For a block, use {name}`Resolved.Query.rankedRun` with the default certificate when
{name}`Resolved.Query.coveredWith` covers the statement, readiness gives
{name}`Resolved.Readiness.noneFails`, and {name}`Resolved.Query.listable` is false.
Other statements give {lean}`(none : Option (Ranked (List Value)))`.
For example, the sample for {lit}`SELECT group_concat(c) FROM t` uses scan order.
Omit the initial database for a single-state query. -/
def Resolved.Query.permittedOn (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database := none) : Option (Ranked (List Value)) :=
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
    else none

end Belay.Sqlite.Model
