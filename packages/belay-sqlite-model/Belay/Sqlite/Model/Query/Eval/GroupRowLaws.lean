module

public import Belay.Sqlite.Model.Query.Eval.GroupRow
import all Belay.Sqlite.Model.Query.Eval.GroupRow

public section

set_option doc.verso true

/-! A group uses its first row when no aggregate decides which row to read. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every query without a deciding call, the row of a group is its first row. Proof sketch:
with {lit}`none` in place of the deciding call, {name}`Query.groupRow` is its first-row branch. -/
@[simp] theorem Query.groupRow_none {context : EvalContext} {query : Query} {group : List (List Value)}
    (none : query.deciding = none) : query.groupRow context group = group.headD [] := by
  simp [Query.groupRow, none]

end Belay.Sqlite.Model.Resolved
