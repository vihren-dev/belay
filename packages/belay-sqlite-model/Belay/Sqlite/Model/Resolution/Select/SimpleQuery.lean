module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep

public section

set_option doc.verso true

/-! A resolved SELECT with no aggregation, ordering or window. -/

namespace Belay.Sqlite.Model.Resolved

/-- The plain query of the given sources, {lit}`WHERE` condition and result columns with their
names: it is not an aggregate query, and has no grouping, ordering, window, {lit}`HAVING`,
{lit}`DISTINCT` or compound, and it reads no cell of an outer query. For example, the query of
{lit}`SELECT 1 FROM t WHERE p` is {lit}`Query.simple [QuerySource.first 0] (some p) [.scalar 1] ["1"]`. -/
def Query.simple (sources : List QuerySource) (filter : Option Expr) (columns : List Output) (names : List String) :
    Query :=
  { sources, filter, aggregate := false, groupBy := [], columns, names, orderBy := [], offset := 0, limit := none,
    limitParameter := none, offsetParameter := none, outer := 0, aggregates := [], having := none, distinct := none }

/-- The query {lit}`SELECT 1 WHERE c` of a resolved condition {lit}`c`: it has no source, the one result
column {lit}`1` named {lit}`"1"`, and no other clause. -/
abbrev Query.selectOneWhere (condition : Expr) : Query :=
  Query.simple [] (some condition) [.scalar (.literal (.integer 1))] ["1"]

end Belay.Sqlite.Model.Resolved
