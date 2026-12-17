module

public import Belay.Sqlite.Model.Resolution.Select.QueryExpressions
import all Belay.Sqlite.Model.Resolution.Select.QueryExpressions

public section

set_option doc.verso true

/-! The expressions checked before running a query block. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every query, inspect the filter first, then each source and finally the
expressions for the retained rows. Proof sketch: unfold {name}`Query.expressions`. -/
theorem Query.expressions_eq (query : Query) :
    query.expressions =
      query.filter.toList ++ query.sources.flatMap QuerySource.expressions ++ query.keptExpressions := by
  rfl

end Belay.Sqlite.Model.Resolved
