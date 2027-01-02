module

public import BelaySqliteDomain.Write.Source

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

end Resolved

end Belay.Sqlite.Model
