module

import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Select.SourceList
public import Belay.Sqlite.Model.Resolution.Select.SourceList

public section

set_option doc.verso true

/-! A SELECT without FROM or joins has no sources. -/

namespace Belay.Sqlite.Model

/-- A {lit}`SELECT` without {lit}`FROM` and without joins resolves to no source and no scope, for
any catalog. Proof sketch: unfold the resolver; there is no table to look up. -/
theorem resolveSources_none (catalog : Catalog) :
    resolveSources catalog none [] = .ok ([], []) := by
  simp [resolveSources, resolveSourcesTraced, traced_drop]

end Belay.Sqlite.Model
