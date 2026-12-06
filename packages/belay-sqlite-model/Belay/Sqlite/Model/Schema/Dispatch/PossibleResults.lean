import Belay.Sqlite.Model.Schema.Dispatch.Execution
import Belay.Sqlite.Model.Queries.Evaluation.PossibleResults

set_option doc.verso true

/-! The results that SQLite may give for a query (ADR 0018, D6, ADR 0034). SQLite promises the
order of {lit}`ORDER BY` only: rows that its terms do not separate, and every row of a query without
{lit}`ORDER BY`, may come in any order. So the model gives each result as ranked rows, each tie
group a bag of rows, and gives every result that a window cuts out of the groups: a group that
{lit}`LIMIT` or {lit}`OFFSET` cuts may give any of its rows that the window takes.
{lit}`PossibleResultsLaws.lean` relates the list to the one result of {lit}`Query.results`. -/

namespace Belay.Sqlite.Model

/-- The listed rankings of a SELECT statement. A linked result with a single ranking gives
a singleton list with that canonical ranking. Other linked answers give no list. For a block
with source rows and a bound window, use {name}`Resolved.Query.possibleResults`.
For example, a single literal row has one ranking. Omit the initial database outside a
two-state observation. -/
def Resolved.Query.possibleOn (query : Resolved.Query) (clock : Int) (counters : Counters)
    (parameters : List Value) (database : Database) (subqueries : List Resolved.Query)
    (initial : Option Database := none) : Option (List (Bags.Ranked (List Value))) :=
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  let ran := query.runOn clock counters parameters database subqueries initial
  match query.nestedAnswer subqueries context database initial ran with
  | some (.rows _ (some ranking)) => some [ranking.canon]
  | some .refused | some .overflow | some .mismatch | some .function
  | some (.rows _ none) => none
  | none => (query.source context database initial).bind fun source =>
      (query.bindWindow parameters).map fun bound => bound.possibleResults context source.rows

end Belay.Sqlite.Model
