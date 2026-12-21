module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.ResolveState
public import Belay.Sqlite.Model.Resolution.Scope.Resolved
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Write.WriteStages

public section

set_option doc.verso true

/-! The catalog follows statement resolution while the trace keeps the recorded names. -/

namespace Belay.Sqlite.Model

/-- The state after a statement that is not transaction control
({name}`ResolveState.withCatalog`) with the trace of the resolution. -/
def ResolveState.withCatalogTraced (state : ResolveState) (result : TracedResolution) :
    Traced NodeRestriction (Resolved.Statement × ResolveState) :=
  ⟨state.withCatalog result.drop, result.trace⟩

end Belay.Sqlite.Model
