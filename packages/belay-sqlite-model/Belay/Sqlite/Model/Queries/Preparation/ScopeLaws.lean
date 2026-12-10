import Belay.Sqlite.Model.Queries.Preparation.ScopeNames

set_option doc.verso true

/-! Laws of name resolution over a scope ({lit}`Scope.resolveName`): without right and full
joins, a name reads one column, at every depth of a subquery's scope. -/

namespace Belay.Sqlite.Model

/-- Whether a name resolution reads only its first column: missing, ambiguous, or found
with the one position of its first column. -/
def NameResolution.single : NameResolution → Prop
  | .found first reads => reads = [first]
  | .missing | .ambiguous => True

end Belay.Sqlite.Model
