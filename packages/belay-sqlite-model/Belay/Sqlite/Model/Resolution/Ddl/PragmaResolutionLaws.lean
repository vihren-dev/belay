module

public import Belay.Sqlite.Model.Resolution.Ddl.PragmaResolution
public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
import all Belay.Sqlite.Model.Resolution.Ddl.PragmaQueries
import all Belay.Sqlite.Model.Resolution.Ddl.PragmaResolution
import all Belay.Sqlite.Model.Resolution.Scope.ResolveState
import all Belay.Sqlite.Model.Resolution.Scope.StatementCatalog

public section

set_option doc.verso true

/-! A pragma either changes a setting or leaves the state and catalog unchanged. -/

namespace Belay.Sqlite.Model

/-- For every state and pragma that resolves, one of these holds:

* the result is a setting with a value, and the next state is the state with the setting at
  that value ({name}`ResolveState.set`);
* the next state is the state, the resolved statement leaves the catalog as it is
  ({name}`Resolved.Statement.applyCatalog`), and it is not control
  ({name}`Resolved.Statement.isControl`).

Proof sketch: by cases on the pragma; each branch is a definition. -/
theorem resolvePragma_cases {state next : ResolveState} {pragma : Syntax.Pragma} {resolved : Resolved.Statement}
    (ok : resolvePragma state pragma = .ok (resolved, next)) :
    (∃ setting on, resolved = .setting setting on ∧ next = state.set on setting) ∨
      (next = state ∧ resolved.applyCatalog state.catalog = state.catalog ∧ resolved.isControl = false) := by
  unfold resolvePragma at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .inl ⟨_, _, rfl, rfl⟩)
    | (cases ok; exact .inr ⟨rfl, rfl, rfl⟩)
    | cases ok

end Belay.Sqlite.Model
