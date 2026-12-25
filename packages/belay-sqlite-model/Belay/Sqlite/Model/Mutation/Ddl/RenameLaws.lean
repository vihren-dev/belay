module

public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment

public import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Resolution.Exec
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Resolution.Ddl.BoundsLaws
import Belay.Sqlite.Model.Resolution.Ddl.DdlOutcomeLaws
import Belay.Sqlite.Model.Resolution.Select.CallBoundsLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges

public section

set_option doc.verso true

/-! Renaming an object preserves the information that execution keeps in its catalog outline. -/

namespace Belay.Sqlite.Model

open Syntax

/-- A successful traversal preserves the list of projections if each successful edit preserves its projection. -/
private theorem mapM_some_keeps {α β : Type} (edit : α → Option α) (project : α → β)
    (keeps : ∀ a b, edit a = some b → project b = project a) :
    ∀ {xs ys : List α}, xs.mapM edit = some ys → ys.map project = xs.map project
  | [], _, ok => by simpa using congrArg (List.map project) (Option.some.inj ok).symm
  | x :: xs, _, ok => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨y, first, ys, rest, rfl⟩ := ok
    simp only [List.map_cons, keeps _ _ first, mapM_some_keeps edit project keeps rest]

/-- Editing a CHECK changes only its label and its source. -/
private theorem checks_blank (target : LabelTarget) (style : RenameStyle) (new : Identifier)
    {xs ys : List CheckConstraint} (ok : xs.mapM (·.rename target style new) = some ys) :
    ys.map CheckConstraint.blankNames = xs.map CheckConstraint.blankNames := by
  apply mapM_some_keeps _ _ _ ok
  intro check result found
  rw [CheckConstraint.rename_eq] at found
  split at found
  · cases found; rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
    rfl

/-- Renaming all checks on a table preserves its shape with the names erased. -/
private theorem renameChecks_blank {table result : CatalogTable} {target : LabelTarget}
    {style : RenameStyle} {new : Identifier} (ok : table.renameChecks target style new = some result) :
    result.blankNames = table.blankNames := by
  simp only [CatalogTable.renameChecks_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨columns, cols, checks, checked, rfl⟩ := ok
  have columnEq := mapM_some_keeps _ CatalogColumn.blankNames (fun col result found => by
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
    obtain ⟨_, h, rfl⟩ := found
    simp [CatalogColumn.blankNames, checks_blank target style new h]) cols
  simp only [CatalogTable.blankNames, columnEq, checks_blank target style new checked]

/-- Changing only the parent names of foreign keys preserves the table shape with names erased. -/
private theorem foreignKeys_blank (table : CatalogTable) (change : ForeignKey → ForeignKey)
    (same : ∀ k, (change k).blankNames = k.blankNames) :
    (table.mapForeignKeys change).blankNames = table.blankNames := by
  simp [CatalogTable.mapForeignKeys_eq, CatalogTable.blankNames, CatalogColumn.blankNames,
    List.map_map, Function.comp_def, same]

/-- Changing a column name at any position leaves the list of blank columns intact. -/
private theorem renameColumn_blank (columns : List CatalogColumn) (index : Nat) (new : Identifier) :
    (columns.modify index (fun col => { col with name := new })).map CatalogColumn.blankNames =
      columns.map CatalogColumn.blankNames := by
  induction columns generalizing index with
  | nil => simp
  | cons col rest ih =>
    cases index with
    | zero => rfl
    | succ i => exact congrArg (col.blankNames :: ·) (ih i)

/-- Changing the parent table or parent column names preserves every blank foreign key. -/
private theorem foreignKeyChange_blank (request : RenameRequest) (old column : Identifier) (key : ForeignKey) :
    (request.foreignKeyChange old column key).blankNames = key.blankNames := by
  rw [RenameRequest.foreignKeyChange_eq]
  cases request.target <;> simp only [ForeignKey.renameParent_eq, ForeignKey.renameParentColumn_eq] <;> split <;> rfl

/-- The successful edit of the table named in the ALTER statement preserves its blank shape. -/
private theorem ownTable_blank {request : RenameRequest} {old column : Identifier} {table result : CatalogTable}
    (ok : request.renameOwnTable old column table = some result) : result.blankNames = table.blankNames := by
  rw [RenameRequest.renameOwnTable_eq] at ok
  split at ok
  · rw [CatalogTable.renamedTable_eq] at ok
    obtain ⟨checked, h, rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [foreignKeys_blank, renameChecks_blank h]
    intro key; rw [ForeignKey.renameParent_eq]; split <;> rfl
  · simp only [CatalogTable.renamedColumn_eq, Option.map_eq_some_iff] at ok
    obtain ⟨_, ⟨_, ⟨checked, h, rfl⟩, rfl⟩, rfl⟩ := ok
    change ((checked.renameColumnAt _ _).mapForeignKeys _).blankNames = _
    rw [foreignKeys_blank]
    · rw [← renameChecks_blank h]
      simp [CatalogTable.renameColumnAt_eq, CatalogTable.blankNames, renameColumn_blank]
    · intro key; rw [ForeignKey.renameParentColumn_eq]; split <;> rfl
  · cases ok

/-- Each successful object edit preserves the outline of that entry. -/
private theorem renameObject_outline {context : ResolveContext} {catalog : Catalog} {request : RenameRequest}
    {old column : Identifier} {position : Nat} {object result : CatalogObject}
    (ok : renameObject context catalog request old column position object = .ok result) :
    result.entry.outline = object.entry.outline := by
  rw [renameObject_eq] at ok
  split at ok <;> rename_i entry
  · repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (cases ok; simp only [entry, CatalogEntry.outline]; exact congrArg _ (ownTable_blank (by assumption)))
      | (cases ok; simp only [entry, CatalogEntry.outline]; exact congrArg _ (foreignKeys_blank _ _ (foreignKeyChange_blank request old column)))
  · cases ok; rfl
  all_goals
    simp only [Functor.map, Except.map] at ok
    split at ok <;> cases ok
    simp [entry, CatalogEntry.outline]

/-- Every successful {name}`renameCatalog` preserves the input catalog's outline.
Proof sketch: each object edit preserves its entry outline. Mapping those equalities over
the objects in position order gives the same list. The final checks return that list of objects. -/
theorem renameCatalog_sameOutline {context : ResolveContext} {catalog renamed : Catalog}
    {request : RenameRequest} {old column : Identifier}
    (ok : renameCatalog context catalog request old column = .ok renamed) :
    catalog.sameOutline renamed = true := by
  rw [renameCatalog_eq] at ok
  simp only [exceptBind_eq_ok] at ok
  obtain ⟨stored, first, _, _, last⟩ := ok
  split at last <;> cases last
  have same := mapM_ok_map_eq _ (fun object : CatalogObject => object.entry.outline)
    (fun item : CatalogObject × Nat => item.1.entry.outline)
    (fun _ _ h => renameObject_outline h) first
  rw [show catalog.zipIdx.map (fun item => item.1.entry.outline) =
      catalog.outline by
    change List.map ((fun (o : CatalogObject) => o.entry.outline) ∘ Prod.fst) _ = _
    rw [← List.map_map, List.zipIdx_map_fst]
    rfl] at same
  simpa [Catalog.sameOutline, Catalog.outline] using same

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
    {env : ReadEnvironment} (ok : resolveRenameTable context catalog tableName newName env = .ok (statement, after)) :
    RenameOutcome context.profile.limits catalog after statement := by
  exact renameOutcome_of_resolution (resolveRenameTable_resolution context catalog after tableName newName statement ok)

/-- For every successful RENAME COLUMN resolution: {name}`RenameOutcome`. Proof sketch: as for RENAME TO. -/
theorem resolveRenameColumn_outcome (context : ResolveContext) (catalog after : Catalog)
    (tableName column newName : Identifier) (columnToken : String) (quoted : Bool) (statement : Resolved.Statement)
    {env : ReadEnvironment} (ok : resolveRenameColumn context catalog tableName column newName columnToken quoted env = .ok (statement, after)) :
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
