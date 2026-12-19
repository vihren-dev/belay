module

import Belay.Sqlite.Model.Query.Eval.QueryEval
import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- The order of a query's records by its {lit}`ORDER BY` terms: {lit}`query.recordOrder a b` is
true when the sort values of {lit}`a` come before those of {lit}`b`, or tie with them, by the
direction and the collation of each term ({name}`compareSort`). Without {lit}`ORDER BY`, it is
true for every two records. -/
def Query.recordOrder (query : Query) (first second : Record) : Bool :=
  (compareSort (query.orderBy.map fun term => (term.descending, term.collation)) first.2 second.2).isLE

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

end Belay.Sqlite.Model.Resolved
