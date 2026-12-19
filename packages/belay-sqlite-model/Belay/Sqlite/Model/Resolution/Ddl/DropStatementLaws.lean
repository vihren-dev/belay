module

public import Belay.Sqlite.Model.Resolution.Ddl.Drops
import all Belay.Sqlite.Model.Resolution.Ddl.Drops
import all Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
import all Belay.Sqlite.Model.Resolution.Scope.StatementCatalog

public section

set_option doc.verso true

/-! The resolution laws of DROP TABLE, DROP VIEW and DROP INDEX: each changes the catalog
by one {name}`Belay.Sqlite.Model.CatalogStep`, and the catalog after it is the catalog change of its resolved
statement. {lit}`NamesSpec.lean` and {lit}`ResolveStatementFacts.lean` use them for every
statement. -/

namespace Belay.Sqlite.Model

/-- For every successful DROP TABLE resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: split the resolver branches. A prepare error keeps the catalog by
{name}`CatalogStep.same`. A resolved drop removes the statement's positions by
{name}`CatalogStep.remove`. -/
theorem resolveDropTable_step (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropTable catalog name ifExists = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveDropTable at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact .same) | (cases ok; exact .remove _) | cases ok

/-- For every successful DROP INDEX resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: split the resolver branches. A prepare error keeps the catalog by
{name}`CatalogStep.same`. A resolved drop removes the statement's positions by
{name}`CatalogStep.remove`. The restriction branch cannot resolve successfully. -/
theorem resolveDropIndex_step (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropIndex catalog name ifExists = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveDropIndex at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact .same) | (cases ok; exact .remove _) | cases ok

/-- For every successful resolution of DROP TABLE, the catalog after it is
{name}`Resolved.Statement.applyCatalog` of the resolved statement, which is not
transaction control. Proof sketch: every branch returns the input catalog with a prepare
error, or a drop with {name}`Catalog.drop` of its positions. -/
theorem resolveDropTable_applyCatalog (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropTable catalog name ifExists = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveDropTable at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | (cases ok)

/-- For every successful resolution of DROP INDEX, the catalog after it is
{name}`Resolved.Statement.applyCatalog` of the resolved statement, which is not
transaction control. Proof sketch: as for DROP TABLE. -/
theorem resolveDropIndex_applyCatalog (catalog after : Catalog) (name : Identifier)
    (ifExists : Bool) (statement : Resolved.Statement)
    (ok : resolveDropIndex catalog name ifExists = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveDropIndex at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | (cases ok)

/-- For every successful DROP VIEW resolution, one {name}`CatalogStep` relates the
input catalog to the output catalog.

Proof sketch: split the resolver branches. A prepare error keeps the catalog by
{name}`CatalogStep.same`. A resolved drop removes the statement's positions by
{name}`CatalogStep.remove`. -/
theorem resolveDropView_step (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropView catalog name ifExists = .ok (statement, after)) :
    CatalogStep catalog after := by
  unfold resolveDropView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact .same) | (cases ok; exact .remove _) | cases ok

/-- Every successful DROP VIEW resolution gives the catalog change of its
resolved statement, which is not transaction control. Proof sketch: each branch
returns a prepare error or a drop with exactly its removed positions. -/
theorem resolveDropView_applyCatalog (catalog after : Catalog) (name : Identifier) (ifExists : Bool)
    (statement : Resolved.Statement) (ok : resolveDropView catalog name ifExists = .ok (statement, after)) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  unfold resolveDropView at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first | (cases ok; exact ⟨rfl, rfl⟩) | cases ok

end Belay.Sqlite.Model
