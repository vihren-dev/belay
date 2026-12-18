module

import all Belay.Sqlite.Model.Resolution.Scope.ResolveState

import all Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.ResolveState
public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The resolution state after the statement: BEGIN saves the catalog unless a catalog is
already saved, COMMIT drops the saved catalog, ROLLBACK restores it, a setting pragma sets the
setting that it carries ({name}`ResolveState.set`), and every other statement applies
{name}`Resolved.Statement.applyCatalog` to the catalog and keeps the saved one. Every statement
keeps the settings, except the setting pragma. -/
def ResolveState.after (state : ResolveState) : Resolved.Statement → ResolveState
  | .begin => { state with saved := state.saved.getD state.catalog }
  | .commit => { state with saved := none }
  | .rollback => { state with catalog := state.saved.getD state.catalog, saved := none }
  | .setting setting on => state.set on setting
  | statement@(.createTable ..) | statement@(.createView ..) | statement@(.createIndex ..) | statement@(.createTrigger ..)
  | statement@(.addColumn ..) | statement@(.rewrite _) | statement@(.dropColumn ..) | statement@(.drop ..)
  | statement@(.insert ..) | statement@(.update ..) | statement@(.upsert ..) | statement@(.insertSelect ..) | statement@(.delete ..)
  | statement@(.prepareError _) | statement@(.query ..) =>
    { state with catalog := statement.applyCatalog state.catalog }

/-- For every state and statement that is not transaction control or a setting
({name}`Resolved.Statement.isControl`), {name}`ResolveState.after` applies the statement's
catalog change and keeps the saved catalog and the settings. Proof sketch: case analysis on the
statement: BEGIN, COMMIT, ROLLBACK and the setting contradict the premise, and every other
constructor is the definition. -/
theorem ResolveState.after_of_isControl (state : ResolveState) {statement : Resolved.Statement}
    (ordinary : statement.isControl = false) :
    state.after statement = { state with catalog := statement.applyCatalog state.catalog } := by
  cases statement with
  | begin | commit | rollback | setting => cases ordinary
  | createTable | createView | createIndex | createTrigger | addColumn | rewrite | dropColumn | drop | insert | update | upsert | insertSelect | delete
  | prepareError | query => rfl

/-- The resolution state is valid under the limits: the current catalog is valid
({name}`Catalog.Valid`), and so is the catalog that an open transaction saved, if there is one. -/
def ResolveState.Valid (limits : Limits) (state : ResolveState) : Prop :=
  state.catalog.Valid limits ∧ ∀ saved, state.saved = some saved → saved.Valid limits

/-! The current and saved catalog properties used by resolver proofs.
{name}`Belay.Sqlite.Model.ResolveState.after` describes transaction and setting changes;
{name}`Belay.Sqlite.Model.ResolveState.Valid` requires both catalogs to be valid. -/

/-- BEGIN keeps the saved catalog if a transaction is active.
Otherwise it saves the current catalog. All other fields stay the same.
Proof sketch: reduce the BEGIN case of the transition. -/
theorem ResolveState.after_begin (state : ResolveState) :
    state.after .begin = { state with saved := state.saved.getD state.catalog } := by rfl

/-- COMMIT clears the saved catalog. Proof sketch: compute the transition. -/
theorem ResolveState.after_commit (state : ResolveState) :
    state.after .commit = { state with saved := none } := by rfl

/-- ROLLBACK restores the saved catalog if present and clears the snapshot.
Proof sketch: compute the transition. -/
theorem ResolveState.after_rollback (state : ResolveState) :
    state.after .rollback = { state with catalog := state.saved.getD state.catalog, saved := none } := by rfl

/-- A setting changes neither the current nor saved catalog.
Proof sketch: inspect each supported setting. -/
theorem ResolveState.after_setting_catalogs (state : ResolveState) (setting : Syntax.PragmaSetting) (on : Bool) :
    (state.after (.setting setting on)).catalog = state.catalog ∧
    (state.after (.setting setting on)).saved = state.saved := by
  cases setting <;> exact ⟨rfl, rfl⟩

/-- Validity covers the current catalog and the saved catalog if present.
Proof sketch: unfold the two requirements. -/
theorem ResolveState.valid_iff (limits : Limits) (state : ResolveState) :
    state.Valid limits ↔ state.catalog.Valid limits ∧ ∀ saved, state.saved = some saved → saved.Valid limits := by rfl

/-- A successful catalog update changes only the catalog field of the resolution state.
Proof sketch: inspect the underlying resolution result and eliminate the error case. -/
theorem ResolveState.withCatalog_ok {state next : ResolveState} {resolved : Resolved.Statement}
    {result : StatementResolution} (ok : state.withCatalog result = .ok (resolved, next)) :
    ∃ catalog, result = .ok (resolved, catalog) ∧ next = { state with catalog } := by
  rcases result with _ | ⟨statement, after⟩
  · cases ok
  · simp only [ResolveState.withCatalog, Except.map, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨_, rfl, rfl⟩

/-- A prepare error leaves the resolution state unchanged.
Proof sketch: compute its catalog transition. -/
theorem ResolveState.after_prepareError (state : ResolveState) (error : PrepareError) :
    state.after (.prepareError error) = state := by rfl

/-- The state after a setting uses the corresponding setting update.
Proof sketch: compute the setting case. -/
theorem ResolveState.after_setting (state : ResolveState) (setting : Syntax.PragmaSetting) (on : Bool) :
    state.after (.setting setting on) = state.set on setting := by rfl

/-- Settings leave both catalogs valid. Proof sketch: each update changes only one flag. -/
theorem ResolveState.Valid.set {state : ResolveState} {limits : Limits} (valid : state.Valid limits)
    (setting : Syntax.PragmaSetting) (on : Bool) : (state.set on setting).Valid limits := by
  cases setting <;> exact valid

/-- Starting a script with a valid catalog gives a valid resolution state.
Proof sketch: the initial state has no saved catalog. -/
theorem ResolveState.valid_initial (profile : Profile) {catalog : Catalog}
    (valid : catalog.Valid profile.limits) : (ResolveState.initial profile catalog).Valid profile.limits := by
  exact ⟨valid, by simp [ResolveState.initial]⟩

/-- Resolution starts with the supplied catalog and no transaction snapshot.
Proof sketch: compute the two fields of the initial state. -/
theorem ResolveState.initial_catalog_saved (profile : Profile) (catalog : Catalog) :
    (ResolveState.initial profile catalog).catalog = catalog ∧
    (ResolveState.initial profile catalog).saved = none := by
  exact ⟨rfl, rfl⟩

/-- A catalog resolver changes only the catalog field on success.
Proof sketch: unfold the result map and its state update. -/
theorem ResolveState.withCatalog_eq (state : ResolveState) (result : StatementResolution) :
    state.withCatalog result = result.map fun (statement, catalog) =>
      (statement, { state with catalog := catalog }) := by rfl

/-- A setting changes only the corresponding connection flag.
Proof sketch: split on the supported flags. -/
theorem ResolveState.set_eq (state : ResolveState) (on : Bool) (setting : Syntax.PragmaSetting) :
    state.set on setting = match setting with
    | .foreignKeys => { state with foreignKeys := on }
    | .recursiveTriggers => { state with recursiveTriggers := on } := by
  cases setting <;> rfl

end Belay.Sqlite.Model
