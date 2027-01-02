module

public import BelaySqliteDomain.Read.Context

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import BelaySqliteDomain.Expressions.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import BelaySqliteDomain.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Eval.NestedQuery
import BelaySqliteDomain.Resolution.Exec -- shake: keep

public import Belay.Sqlite.Model.Query.Steps.BlockCertainty

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

namespace Resolved

/-- The tie groups of a query's result rows: the records ({name}`Query.uniqueRecords`) in the
stable order of {name}`Query.recordOrder`, cut into the longest runs that the {lit}`ORDER BY`
terms do not separate ({name}`Bags.Ranked.rankLists`), each run as the list of its result rows.
Without {lit}`ORDER BY`, all the rows are one group. -/
def Query.tieGroupRows (context : EvalContext) (query : Query) (rows : List (List Value)) :
    List (List (List Value)) :=
  (Bags.Ranked.rankLists query.recordOrder (query.uniqueRecords context rows)).map (·.map Prod.fst)

/-- Every result that SQLite may give for the query over its source rows, as ranked rows
({name}`Bags.Ranked`) in canonical form ({name}`Bags.Ranked.canon`): the tie groups of the query
({name}`Query.tieGroupRows`), and each choice of the rows that the window of {lit}`OFFSET` and
{lit}`LIMIT` takes from a group that it cuts ({name}`Bags.Ranked.windowResults`). Each list of
rows that a result permits ({name}`Bags.Ranked.arrange`) is a list that SQLite may give. For
example, {lit}`SELECT a FROM t ORDER BY a LIMIT 1` over the values 1, 1 and 2 has one result, the
group of one row 1, and {lit}`SELECT a FROM t ORDER BY b LIMIT 1` over the rows {lit}`(1, 0)` and
{lit}`(2, 0)` has two, one for each row. -/
def Query.possibleResults (context : EvalContext) (query : Query) (rows : List (List Value)) :
    List (Bags.Ranked (List Value)) :=
  (Bags.Ranked.windowResults query.offset query.limit (query.tieGroupRows context rows)).map Bags.Ranked.canon

/-! Streaming, failure and ordering tests for SELECT as an insertion source. -/

/-- Whether the query reads one table by a scan, row by row, without a step that holds rows back: one
table as the only source, no compound, no aggregate, no {lit}`DISTINCT`, no {lit}`ORDER BY`, and no
{lit}`OFFSET` (after the binding of a parameter of the window, {name}`Query.bindWindow`). SQLite then evaluates the {lit}`WHERE` condition and the result columns of each row
when it reads the row, so the first row that fails stops the production. -/
def Query.scansRows (query : Query) : Bool :=
  query.compound.isNone && !query.aggregate && query.groupBy.isEmpty && query.distinct.isNone &&
    query.orderBy.isEmpty && query.offset == 0 &&
    (match query.sources with
      | [join] => (match join.source with
        | .table _ => true
        | .initialTable _ | .each .. | .subquery .. | .pragma _ => false)
      | [] | _ :: _ :: _ => false)

/-- The fault of reading one source row of a query that {name}`Query.scansRows`: the fault of the
{lit}`WHERE` condition, else, for a row that it keeps, the fault of the result columns. -/
def Query.rowFault (context : EvalContext) (query : Query) (row : List Value) : Fault :=
  let columns := (query.columns.flatMap Output.scalars).foldl (fun fault term => fault.join (term.evaluate context row).2) Fault.none
  match query.filter with
  | none => columns
  | some condition =>
    let (value, fault) := condition.evaluate context row
    if fault != .none then fault else if truthy value then columns else .none

/-- Whether the query gives its rows in an order that the model describes without a choice of
SQLite: a total {lit}`ORDER BY`, where the rows of each group of equal sort keys are the same row. -/
def Query.totallyOrdered (context : EvalContext) (query : Query) (rows : List (List Value)) : Bool :=
  !query.orderBy.isEmpty && (query.tieGroupRows context rows).all fun group => group.eraseDups.length ≤ 1

/-- Whether a {lit}`WHERE` condition has an {lit}`OR`, which SQLite may answer with several indexes
one after the other. -/
def Query.hasOrCondition (query : Query) : Bool :=
  query.filter.any (·.any fun term => term matches .or ..)

end Resolved

end Belay.Sqlite.Model
