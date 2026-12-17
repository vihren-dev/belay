module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep

public section

set_option doc.verso true

/-! The resolved query for a repeated grouping key. -/

namespace Belay.Sqlite.Model.Resolved

/-- Group the given sources by one key with the supplied collation, after applying the
optional {lit}`WHERE` condition. Keep groups with {lit}`HAVING count(*) > 1`. The only
aggregate is {lit}`count(*)`. The single named result column uses the supplied expression,
for example the literal {lit}`1` or the grouping key. The query has no ordering, window,
{lit}`DISTINCT` or compound and reads no outer cells. -/
def Query.duplicateKeys (sources : List QuerySource) (filter : Option Expr) (column : Expr) (name : String) (key : Expr)
    (collation : Collation) : Query :=
  { sources, filter, aggregate := true, groupBy := [(key, collation)],
    columns := [.scalar column], names := [name], orderBy := [], offset := 0, limit := none,
    limitParameter := none, offsetParameter := none, outer := 0, aggregates := [.countRows],
    having := some (.compare .gt none (.aggregateValue 0) (.literal (.integer 1)) .binary), distinct := none }

end Belay.Sqlite.Model.Resolved
