module

import Belay.Sqlite.Model.Resolution.Ddl.RenameResolutionLaws
public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
public import Belay.Sqlite.Model.Resolution.Ddl.Renames
public import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Mutation.Ddl.RenameOutlineLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- What a successful resolution of a rename is, for the limits: a prepare error with the catalog unchanged, or
the rewrite with a supported new catalog that preserves the input outline. -/
def RenameOutcome (limits : Limits) (catalog after : Catalog) (statement : Resolved.Statement) : Prop :=
  (after = catalog ∧ ∃ error, statement = .prepareError error) ∨
    (statement = .rewrite after ∧ catalog.sameOutline after = true ∧ after.supported limits = true)

/-- Every catalog edit witnessing a resolved rename preserves the original outline.
Proof sketch: Split the resolution witness into a prepare error and a supported catalog edit. In the latter case the edit determines the outcome. -/
private theorem renameOutcome_of_resolution {context : ResolveContext} {catalog after : Catalog}
    {statement : Resolved.Statement} (result : RenameResolution context catalog after statement) :
    RenameOutcome context.profile.limits catalog after statement := by
  rcases result.cases with failure | ⟨step, supported, _, _, _, edit⟩
  · exact .inl failure
  · exact .inr ⟨step, renameCatalog_sameOutline edit, supported⟩

/-- For every context, catalog, request and names: a successful {name}`finishRename` is a prepare error that
keeps the catalog, or a rewrite with a supported catalog. Proof sketch: the failure of the rewrite is a
prepare error with the catalog unchanged or a restriction, which is no success; its success is
{name}`renameCatalog_supported`. -/
theorem finishRename_outcome (context : ResolveContext) (catalog after : Catalog) (request : RenameRequest)
    (oldTable oldColumn : Identifier) (statement : Resolved.Statement)
    (ok : finishRename context catalog request oldTable oldColumn = .ok (statement, after)) :
    RenameOutcome context.profile.limits catalog after statement := by
  exact renameOutcome_of_resolution (finishRename_resolution context catalog after request oldTable oldColumn statement ok)

/-- For every successful RENAME TO resolution: {name}`RenameOutcome`. Proof sketch: every branch of the
resolver is a prepare error, a restriction, which is not a success, or {name}`finishRename`. -/
theorem resolveRenameTable_outcome (context : ResolveContext) (catalog after : Catalog) (tableName newName : Identifier)
    (statement : Resolved.Statement)
    (ok : resolveRenameTable context catalog tableName newName = .ok (statement, after)) :
    RenameOutcome context.profile.limits catalog after statement := by
  exact renameOutcome_of_resolution (resolveRenameTable_resolution context catalog after tableName newName statement ok)

/-- For every successful RENAME COLUMN resolution: {name}`RenameOutcome`. Proof sketch: as for RENAME TO. -/
theorem resolveRenameColumn_outcome (context : ResolveContext) (catalog after : Catalog)
    (tableName column newName : Identifier) (columnToken : String) (quoted : Bool) (statement : Resolved.Statement)
    (ok : resolveRenameColumn context catalog tableName column newName columnToken quoted = .ok (statement, after)) :
    RenameOutcome context.profile.limits catalog after statement := by
  exact renameOutcome_of_resolution (resolveRenameColumn_resolution context catalog after tableName column newName columnToken quoted statement ok)

/-- For every outcome of a rename: the catalog change is one step. Proof sketch: a prepare error keeps the
catalog; a rewrite has unique names, because its catalog is supported ({name}`Catalog.supported_iff`). -/
theorem RenameOutcome.step {limits : Limits} {catalog after : Catalog} {statement : Resolved.Statement}
    (outcome : RenameOutcome limits catalog after statement) : CatalogStep catalog after := by
  rcases outcome with ⟨rfl, _⟩ | ⟨_, _, supported⟩
  · exact .same
  · exact .rewrite after ((Catalog.supported_iff limits after).mp supported).1

/-- For every outcome of a rename: the catalog after it is the catalog change of its statement, which is
not transaction control. Proof sketch: a prepare error and a rewrite each define it. -/
theorem RenameOutcome.applyCatalog {limits : Limits} {catalog after : Catalog} {statement : Resolved.Statement}
    (outcome : RenameOutcome limits catalog after statement) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  exact renameStatement_catalog (outcome.imp_right And.left)

/-- For every outcome of a rename and valid catalog before it: the catalog after it is valid. Proof sketch: a
prepare error keeps the catalog, and a rewrite is supported under the limits by its test. -/
theorem RenameOutcome.valid {limits : Limits} {catalog after : Catalog} {statement : Resolved.Statement}
    (outcome : RenameOutcome limits catalog after statement) (current : catalog.supported limits = true) :
    after.supported limits = true := by
  rcases outcome with ⟨rfl, _⟩ | ⟨_, _, supported⟩
  · exact current
  · exact supported

end Belay.Sqlite.Model
