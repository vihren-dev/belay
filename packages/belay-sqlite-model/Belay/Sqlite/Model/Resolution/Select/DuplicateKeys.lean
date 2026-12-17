module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep

public section

set_option doc.verso true

/-! The resolved query for a repeated grouping key. -/

namespace Belay.Sqlite.Model.Resolved

/-- The duplicate-key query of the given sources, optional {lit}`WHERE` condition, result column with its name, grouping
key and collation: an aggregate query with the one grouping term, the one result column, the one aggregate
{lit}`count(*)` and the condition {lit}`HAVING count(*) > 1`, and without ordering, window, {lit}`DISTINCT` or
compound, that reads no cell of an outer query. The result column is the literal one named {lit}`"1"` for the query
of S4, and a grouped expression such as the key for the query of the guide. -/
def Query.duplicateKeys (sources : List QuerySource) (filter : Option Expr) (column : Expr) (name : String) (key : Expr)
    (collation : Collation) : Query :=
  { sources, filter, aggregate := true, groupBy := [(key, collation)],
    columns := [.scalar column], names := [name], orderBy := [], offset := 0, limit := none,
    limitParameter := none, offsetParameter := none, outer := 0, aggregates := [.countRows],
    having := some (.compare .gt none (.aggregateValue 0) (.literal (.integer 1)) .binary), distinct := none }

end Belay.Sqlite.Model.Resolved
