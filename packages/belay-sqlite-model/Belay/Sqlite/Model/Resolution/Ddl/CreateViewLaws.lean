module

import all Belay.Sqlite.Model.Resolution.Ddl.ViewDefinitions
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
public import Belay.Sqlite.Model.Resolution.Ddl.ViewDefinitions
public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog

import Belay.Sqlite.Model.Catalog.DropKeyLaws
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws

public import Belay.Sqlite.Model.Catalog.CatalogLookupLaws

public section

set_option doc.verso true

/-! The catalog after resolving CREATE VIEW agrees with the resolved statement. -/

namespace Belay.Sqlite.Model

/-- Every successful CREATE VIEW resolution leaves exactly the catalog that its
resolved statement applies, and the statement is not transaction control.
Proof sketch: every branch is a prepare error, empty drop or fresh view append. -/
theorem resolveCreateView_applyCatalog (catalog after : Catalog) (name : Identifier) (ifNotExists : Bool)
    (view : CatalogView) (statement : Resolved.Statement)
    (ok : resolveCreateView catalog name ifNotExists view = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveCreateView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | cases ok

/-- For every valid catalog and successful CREATE VIEW resolution, the resulting
catalog is valid under the same limits. A prepare error preserves the input;
IF NOT EXISTS can leave it unchanged; creation appends a fresh, nonreserved name.
Proof sketch: split resolution and apply {name}`Catalog.Valid.createView` to the
only branch that appends an object. -/
theorem resolveCreateView_valid (limits : Limits) (catalog after : Catalog) (name : Identifier)
    (ifNotExists : Bool) (view : CatalogView) (statement : Resolved.Statement)
    (valid : catalog.Valid limits)
    (ok : resolveCreateView catalog name ifNotExists view = .ok (statement, after)) : after.Valid limits := by
  unfold resolveCreateView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact valid)
    | (cases ok; exact valid.drop (Catalog.DropClosed.nil catalog))
    | (cases ok; exact valid.createView name view (by assumption) (by simpa using ‹¬ reservedName name = true›))
    | cases ok


/-- For every successful CREATE VIEW resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: a prepare error keeps the catalog. For an existing table or view,
{lit}`IF NOT EXISTS` removes no positions. Fresh creation appends the view. -/
theorem resolveCreateView_step (catalog after : Catalog) (name : Identifier) (ifNotExists : Bool)
    (view : CatalogView) (statement : Resolved.Statement)
    (ok : resolveCreateView catalog name ifNotExists view = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveCreateView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .same)
    | (cases ok; exact .remove _)
    | (cases ok; exact .createView _ (by assumption))
    | cases ok

end Belay.Sqlite.Model
