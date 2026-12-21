module

import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedQuery

public section

set_option doc.verso true

/-! Prove which children query expansion produces and when a covered block passes nested
coverage. -/

namespace Belay.Sqlite.Model.Resolved

/-- A query without child indices expands to a single leaf for any query list.
Proof sketch: at either path bound the empty list of edges gives the empty forest. -/
theorem Query.expand?_leaf (q : Query) (subs : List Query) (leaf : q.childIndices = []) :
    q.expand? subs = some (.cons q .nil .nil) := by
  unfold Query.expand?
  cases subs <;> simp [expandChildren, leaf, Occurrences.ofChildren]

end Belay.Sqlite.Model.Resolved
