module

import all Belay.Sqlite.Model.Resolution.Select.Queries
public import Belay.Sqlite.Model.Resolution.Select.Queries
public import Belay.Sqlite.Model.Resolution.Select.QueryBodyTraced

public section

set_option doc.verso true

/-! The query body resolver projects the result of the traced computation. -/

namespace Belay.Sqlite.Model

/-- For every input: the projection of the traced query body is {name}`resolveQueryBody`. A proof that
meets the projection inside a traced resolver rewrites it with this equation. Proof sketch: both sides
are equal by definition. -/
theorem resolveQueryBodyTraced_drop (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes)
    (outerAliases : List Identifier) (pending : List PendingSource) (query : Syntax.Subquery) :
    (resolveQueryBodyTraced dqs scope shapes outerAliases pending query).drop =
      resolveQueryBody dqs scope shapes outerAliases pending query := by rfl

end Belay.Sqlite.Model
