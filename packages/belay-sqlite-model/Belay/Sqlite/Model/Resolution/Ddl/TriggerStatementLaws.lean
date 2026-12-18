module

public import Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions
import all Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions
import all Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
import all Belay.Sqlite.Model.Resolution.Scope.StatementCatalog

public section

set_option doc.verso true

/-! The resolution laws of CREATE TRIGGER and DROP TRIGGER (ADR 0018, D5): each changes the
catalog by one {name}`Belay.Sqlite.Model.CatalogStep`, and the catalog after it is the catalog change
of its resolved statement. {lit}`NamesSpec.lean` and {lit}`ResolveStatementFacts.lean` use them. -/

namespace Belay.Sqlite.Model

/-- For every successful CREATE TRIGGER resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: a prepare error keeps the catalog. For an existing trigger,
{lit}`IF NOT EXISTS` removes no positions. Fresh creation appends the trigger. -/
theorem resolveCreateTrigger_step (catalog after : Catalog) (name : Identifier) (ifNotExists : Bool)
    (trigger : CatalogTrigger) (statement : Resolved.Statement)
    (ok : resolveCreateTrigger catalog name ifNotExists trigger = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveCreateTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .same)
    | (cases ok; exact .remove _)
    | (cases ok; exact .createTrigger _ _ _)
    | cases ok

/-- For every successful DROP TRIGGER resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: a prepare error keeps the catalog. A resolved drop removes the
positions in the statement. -/
theorem resolveDropTrigger_step (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropTrigger catalog name ifExists = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveDropTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact .same) | (cases ok; exact .remove _) | cases ok

/-- For every successful resolution of CREATE TRIGGER, the catalog after it is
{name}`Resolved.Statement.applyCatalog` of the resolved statement, which is not
transaction control. Proof sketch: every branch returns the input catalog with a prepare
error, a drop of no positions, or the catalog of {name}`Catalog.createTrigger`. -/
theorem resolveCreateTrigger_applyCatalog (catalog after : Catalog) (name : Identifier) (ifNotExists : Bool)
    (trigger : CatalogTrigger) (statement : Resolved.Statement)
    (ok : resolveCreateTrigger catalog name ifNotExists trigger = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveCreateTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | (cases ok)

/-- For every successful resolution of DROP TRIGGER, the catalog after it is
{name}`Resolved.Statement.applyCatalog` of the resolved statement, which is not
transaction control. Proof sketch: as for CREATE TRIGGER, with {name}`Catalog.drop`. -/
theorem resolveDropTrigger_applyCatalog (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropTrigger catalog name ifExists = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveDropTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | (cases ok)

/-- For every catalog, trigger name and trigger: a resolution of CREATE TRIGGER without IF NOT EXISTS
gives a prepare error with the catalog unchanged, or the creation of exactly the written trigger at the
end of the catalog with the catalog that holds it. No body executes in either case. Proof sketch: split
the preparation checks of the resolver. -/
theorem createTrigger_resolution_cases {catalog next : Catalog} {name : Identifier}
    {trigger : CatalogTrigger} {resolved : Resolved.Statement}
    (ok : resolveCreateTrigger catalog name false trigger = .ok (resolved, next)) :
    (∃ error, resolved = .prepareError error ∧ next = catalog) ∨
      (resolved = .createTrigger catalog.length name trigger ∧ next = catalog.createTrigger name trigger) := by
  unfold resolveCreateTrigger at ok
  simp only [prepareError, Bool.false_eq_true, ↓reduceIte] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .inl ⟨_, rfl, rfl⟩)
    | (cases ok; exact .inr ⟨rfl, rfl⟩)
    | cases ok

end Belay.Sqlite.Model
