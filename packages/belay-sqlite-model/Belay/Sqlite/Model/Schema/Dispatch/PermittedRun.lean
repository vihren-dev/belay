import Belay.Sqlite.Model.Schema.Dispatch.QueryReadiness
import Belay.Sqlite.Model.Queries.Steps.BlockListable
import Belay.Sqlite.Model.Queries.Steps.RankedRun

set_option doc.verso true

/-! The producer of the output {lit}`Output.permitted` (ADR 0035, D9): a query that the meaning
covers, that the readiness check says no certificate fails, and whose results the model does not
list, gives the canonical result of the default run as a sample. This file has no theorems. The
laws, which show that the meaning permits the sample, are in {lit}`PermittedOutput.lean`. -/

namespace Belay.Sqlite.Model

open Belay.Sqlite.Model.Bags

/-- The one permitted result of a query statement whose results the model does not list (ADR 0035,
D9), in the context of the statement ({name}`Resolved.statementContext`): the canonical form
({name}`Bags.Ranked.canon`) of the ranked result of the run with the default certificate
({name}`Resolved.Query.rankedRun`), when
- the meaning covers the statement ({name}`Resolved.Query.coveredWith`),
- the readiness check ({name}`Resolved.Query.readiness`) gives
  {name}`Resolved.Readiness.noneFails`, and
- the query is not listable ({name}`Resolved.Query.listable`).

Else {lean}`(none : Option (Ranked (List Value)))`, and the output of the statement is the output
of its listed results. For example, {lit}`SELECT group_concat(c) FROM t` over two rows gives the
concatenation in scan order, and the meaning also permits the other order. -/
def Resolved.Query.permittedOn (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database := none) : Option (Ranked (List Value)) :=
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  if query.coveredWith subqueries && query.readiness context database initial == .noneFails &&
      !query.listable context database initial then
    (query.source context database initial).map fun src =>
      (query.rankedRun context src.rows {}).canon
  else none

end Belay.Sqlite.Model
