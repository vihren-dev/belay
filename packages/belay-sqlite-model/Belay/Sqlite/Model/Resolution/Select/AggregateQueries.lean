module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep

public section

set_option doc.verso true

/-! Resolved shapes of a whole-table count and a single aggregate. -/

namespace Belay.Sqlite.Model

namespace Resolved

/-- The count query of the given sources, {lit}`WHERE` condition and result name: an aggregate query of one
group with the one result column {lit}`count(*)`, and without grouping, ordering, window, {lit}`HAVING`,
{lit}`DISTINCT` or compound, that reads no cell of an outer query. -/
def Query.countOf (sources : List QuerySource) (filter : Option Expr) (name : String) : Query :=
  { sources, filter, aggregate := true, groupBy := [], columns := [.aggregate .countRows], names := [name],
    orderBy := [], offset := 0, limit := none, limitParameter := none, offsetParameter := none, outer := 0,
    aggregates := [], having := none, distinct := none }

end Resolved

/-- The whole-table aggregate query of the given sources, {lit}`WHERE` condition, aggregate and result name: an aggregate
query of one group with the one result column the aggregate, and without grouping, ordering, window, {lit}`HAVING`,
{lit}`DISTINCT` or compound, that reads no cell of an outer query, and whose deciding call is the aggregate when it
is {lit}`min` or {lit}`max` ({name}`Resolved.Aggregate.minOrMax`). For example, {lit}`SELECT sum(c) FROM t` is
the whole-table aggregate query of the table, no condition, the aggregate {lit}`sum` of the column {lit}`c`. -/
def Resolved.Query.aggregateOf (sources : List Resolved.QuerySource) (filter : Option Resolved.Expr)
    (aggregate : Resolved.Aggregate) (name : String) : Resolved.Query :=
  { sources, filter, aggregate := true, groupBy := [], columns := [.aggregate aggregate], names := [name],
    orderBy := [], offset := 0, limit := none, limitParameter := none, offsetParameter := none, outer := 0,
    aggregates := [], having := none, distinct := none, deciding := aggregate.minOrMax }

end Belay.Sqlite.Model
