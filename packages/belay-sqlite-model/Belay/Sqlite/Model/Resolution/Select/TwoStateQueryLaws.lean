module

import all Belay.Sqlite.Model.Resolution.Select.TwoStateQuery
public import Belay.Sqlite.Model.Resolution.Select.SelectResolution
public import Belay.Sqlite.Model.Resolution.Select.TwoStateQuery

public section

set_option doc.verso true

/-! Ordinary queries resolve against the current catalog. -/

namespace Belay.Sqlite.Model

/-- For every context, catalogs, query and subqueries such that neither the query nor a subquery has a source
with a schema name, {name}`resolveTwoState` is {name}`resolveSelect` without an initial catalog, whatever the
initial catalog is. In plain words: if no source names a schema, the initial catalog is not used. Proof sketch:
the premise selects the ordinary branch of {name}`resolveTwoState`, and the branch is the right side. -/
theorem resolveTwoState_ordinary (context : ResolveContext) (initial current : Catalog) (query : Syntax.Subquery)
    (subqueries : List Syntax.Subquery) (plain : usesSchema query subqueries = false) :
    resolveTwoState context initial current query subqueries = resolveSelect context current query subqueries := by
  simp [resolveTwoState, plain]

end Belay.Sqlite.Model
