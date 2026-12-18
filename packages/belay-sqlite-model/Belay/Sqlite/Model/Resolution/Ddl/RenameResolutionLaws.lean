module

public import Belay.Sqlite.Model.Resolution.Ddl.RenameCatalog
public import Belay.Sqlite.Model.Resolution.Ddl.Renames
public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Ddl.ResolveRenameDependents
import all Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
import all Belay.Sqlite.Model.Resolution.Ddl.Renames
import all Belay.Sqlite.Model.Resolution.Ddl.RenameCatalog

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every context, catalog, request and names: if {name}`renameCatalog` gives a catalog, the catalog is
supported under the limits of the profile. Proof sketch: the last test of the function is the test of
{name}`Catalog.supported`, and its other steps give the catalog only when the test passes. -/
theorem renameCatalog_supported (context : ResolveContext) (catalog renamed : Catalog) (request : RenameRequest)
    (oldTable oldColumn : Identifier) (ok : renameCatalog context catalog request oldTable oldColumn = .ok renamed) :
    renamed.supported context.profile.limits = true := by
  unfold renameCatalog at ok
  cases first : catalog.zipIdx.mapM fun (object, position) =>
      renameObject context catalog request oldTable oldColumn position object with
  | error failure => simp [first, bind, Except.bind] at ok
  | ok stored =>
    cases second : stored.zipIdx.forM fun (object, position) => checkRenamedObject context stored position object with
    | error failure => simp [first, second, bind, Except.bind] at ok
    | ok _ =>
      simp only [first, second, bind, Except.bind] at ok
      split at ok
      · cases ok; assumption
      · cases ok

/-- A successful rename either reports a prepare error or produces a supported
rewrite witnessed by the request and original names used by the catalog editor. -/
def RenameResolution (context : ResolveContext) (catalog after : Catalog)
    (statement : Resolved.Statement) : Prop :=
  (after = catalog ∧ ∃ error, statement = .prepareError error) ∨
    (statement = .rewrite after ∧ after.supported context.profile.limits = true ∧
      ∃ request old column, renameCatalog context catalog request old column = .ok after)

/-- Clients can recover the original catalog edit from any successful rewrite. -/
theorem RenameResolution.cases {context : ResolveContext} {catalog after : Catalog}
    {statement : Resolved.Statement} (result : RenameResolution context catalog after statement) :
  (after = catalog ∧ ∃ error, statement = .prepareError error) ∨
    (statement = .rewrite after ∧ after.supported context.profile.limits = true ∧
      ∃ request old column, renameCatalog context catalog request old column = .ok after) := result

/-- For every context, catalog, request and names: a successful {name}`finishRename` is a prepare error that
keeps the catalog, or a rewrite with a supported catalog. Proof sketch: the failure of the rewrite is a
prepare error with the catalog unchanged or a restriction, which is no success; its success is
{name}`renameCatalog_supported`. -/
theorem finishRename_resolution (context : ResolveContext) (catalog after : Catalog) (request : RenameRequest)
    (oldTable oldColumn : Identifier) (statement : Resolved.Statement)
    (ok : finishRename context catalog request oldTable oldColumn = .ok (statement, after)) :
    RenameResolution context catalog after statement := by
  unfold finishRename at ok
  cases renamed : renameCatalog context catalog request oldTable oldColumn with
  | error failure =>
    rw [renamed] at ok
    cases failure <;> simp [RenameFailure.resolution, prepareError, restrict] at ok
    left
    exact ⟨ok.2.symm, _, ok.1.symm⟩
  | ok value =>
    rw [renamed] at ok
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact .inr ⟨rfl, renameCatalog_supported context catalog _ request oldTable oldColumn renamed,
      request, oldTable, oldColumn, renamed⟩

/-- For every successful RENAME TO resolution: {name}`RenameResolution`. Proof sketch: every branch of the
resolver is a prepare error, a restriction, which is not a success, or {name}`finishRename`. -/
theorem resolveRenameTable_resolution (context : ResolveContext) (catalog after : Catalog) (tableName newName : Identifier)
    (statement : Resolved.Statement)
    (ok : resolveRenameTable context catalog tableName newName = .ok (statement, after)) :
    RenameResolution context catalog after statement := by
  unfold resolveRenameTable at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | exact finishRename_resolution _ _ _ _ _ _ _ ok
    | (cases ok; exact .inl ⟨rfl, _, rfl⟩)
    | (cases ok)

/-- For every successful RENAME COLUMN resolution: {name}`RenameResolution`. Proof sketch: as for RENAME TO. -/
theorem resolveRenameColumn_resolution (context : ResolveContext) (catalog after : Catalog)
    (tableName column newName : Identifier) (columnToken : String) (quoted : Bool) (statement : Resolved.Statement)
    (ok : resolveRenameColumn context catalog tableName column newName columnToken quoted = .ok (statement, after)) :
    RenameResolution context catalog after statement := by
  unfold resolveRenameColumn at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | exact finishRename_resolution _ _ _ _ _ _ _ ok
    | (cases ok; exact .inl ⟨rfl, _, rfl⟩)
    | (cases ok)

/-- Both possible rename statements apply their reported catalog without transaction control. -/
theorem renameStatement_catalog {catalog after : Catalog} {statement : Resolved.Statement}
    (result : (after = catalog ∧ ∃ error, statement = .prepareError error) ∨ statement = .rewrite after) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  rcases result with ⟨rfl, _, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩

end Belay.Sqlite.Model
