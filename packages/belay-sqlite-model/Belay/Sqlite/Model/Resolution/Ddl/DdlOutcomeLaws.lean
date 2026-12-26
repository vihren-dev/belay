module

public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment

public import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
public import Belay.Sqlite.Model.Resolution.Ddl.ColumnChanges
public import Belay.Sqlite.Model.Resolution.Ddl.RenameDispatch
public import Belay.Sqlite.Model.Resolution.Ddl.RenameEdits
public import Belay.Sqlite.Model.Resolution.Scope.Context
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import all Belay.Sqlite.Model.Resolution.Ddl.ColumnChanges
import all Belay.Sqlite.Model.Resolution.Ddl.RenameDispatch
import all Belay.Sqlite.Model.Resolution.Ddl.RenameEdits
import all Belay.Sqlite.Model.Resolution.Scope.Context

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- What a successful resolution of DROP COLUMN is, for the limits: a prepare error with the catalog unchanged, or
the statement {lean}`Resolved.Statement.dropColumn` of a position and an index whose catalog is the catalog after
the drop ({name}`Catalog.dropColumn`), where the drop is one that {name}`Catalog.droppable` accepts and the catalog
after it is supported under the limits. -/
def DropOutcome (limits : Limits) (catalog after : Catalog) (statement : Resolved.Statement) : Prop :=
  (after = catalog ∧ ∃ error, statement = .prepareError error) ∨
    (∃ position index, statement = .dropColumn position index after ∧ after = catalog.dropColumn position index ∧
      catalog.droppable position index = true ∧ after.supported limits = true)

/-- For every resolution input: a successful {name}`finishDropColumn` is {name}`DropOutcome`. Proof sketch: the
failure of a schema test is a prepare error with the catalog unchanged or a restriction, which is no success; the
other success is guarded by the two tests of the definition. -/
theorem finishDropColumn_outcome (context : ResolveContext) (catalog after : Catalog) (target index : Nat)
    (table : CatalogTable) (declared tableName : Identifier) (statement : Resolved.Statement)
    {env : ReadEnvironment} (ok : finishDropColumn context catalog target index table declared tableName env = .ok (statement, after)) :
    DropOutcome context.profile.limits catalog after statement := by
  unfold finishDropColumn at ok
  cases tests : dropColumnTests context catalog target index table declared tableName env with
  | error failure =>
    rw [tests] at ok
    cases failure <;> simp [RenameFailure.resolution, prepareError, restrict] at ok
    left
    exact ⟨ok.2.symm, _, ok.1.symm⟩
  | ok value =>
    rw [tests] at ok
    simp only [] at ok
    split at ok
    · rename_i guard
      simp only [Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      simp only [Bool.and_eq_true] at guard
      exact .inr ⟨target, index, rfl, rfl, guard.1, guard.2⟩
    · simp [restrict] at ok

/-- For every successful DROP COLUMN resolution: {name}`DropOutcome`. Proof sketch: every branch of the resolver is a
prepare error, a restriction, which is not a success, or {name}`finishDropColumn`. -/
theorem resolveDropColumn_outcome (context : ResolveContext) (catalog after : Catalog) (tableName column : Identifier)
    (columnToken : String) (statement : Resolved.Statement)
    {env : ReadEnvironment} (ok : resolveDropColumn context catalog tableName column columnToken env = .ok (statement, after)) :
    DropOutcome context.profile.limits catalog after statement := by
  unfold resolveDropColumn at ok
  simp only [prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | exact finishDropColumn_outcome _ _ _ _ _ _ _ _ _ ok
    | (cases ok; exact .inl ⟨rfl, _, rfl⟩)
    | (cases ok)

/-- For every outcome of DROP COLUMN: the catalog change is one step. Proof sketch: a prepare error keeps the
catalog; a drop has unique names, because its catalog is supported ({name}`Catalog.supported_iff`). -/
theorem DropOutcome.step {limits : Limits} {catalog after : Catalog} {statement : Resolved.Statement}
    (outcome : DropOutcome limits catalog after statement) : CatalogStep catalog after := by
  rcases outcome with ⟨rfl, _⟩ | ⟨_, _, _, _, _, supported⟩
  · exact .same
  · exact .rewrite after ((Catalog.supported_iff limits after).mp supported).1

/-- For every outcome of DROP COLUMN: the catalog after it is the catalog change of its statement, which is not
transaction control. Proof sketch: a prepare error and a drop each define it. -/
theorem DropOutcome.applyCatalog {limits : Limits} {catalog after : Catalog} {statement : Resolved.Statement}
    (outcome : DropOutcome limits catalog after statement) :
    after = statement.applyCatalog catalog ∧ statement.isControl = false := by
  rcases outcome with ⟨rfl, _, rfl⟩ | ⟨_, _, rfl, _⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- For every outcome of DROP COLUMN and supported catalog before it: the catalog after it is supported. Proof
sketch: a prepare error keeps the catalog, and a drop is supported under the limits by its test. -/
theorem DropOutcome.valid {limits : Limits} {catalog after : Catalog} {statement : Resolved.Statement}
    (outcome : DropOutcome limits catalog after statement) (current : catalog.supported limits = true) :
    after.supported limits = true := by
  rcases outcome with ⟨rfl, _⟩ | ⟨_, _, _, _, _, supported⟩
  · exact current
  · exact supported

/-- A successful DROP COLUMN resolution is a prepare error or an accepted drop
whose stored catalog is the calculated result. Proof sketch: project the two outcome cases. -/
theorem DropOutcome.cases {limits : Limits} {catalog after : Catalog} {statement : Resolved.Statement}
    (outcome : DropOutcome limits catalog after statement) :
    (∃ error, statement = .prepareError error) ∨
    (∃ position index, statement = .dropColumn position index after ∧
      after = catalog.dropColumn position index ∧ catalog.droppable position index = true) := by
  rcases outcome with ⟨_, error⟩ | ⟨position, index, same, stored, droppable, _⟩
  · exact .inl error
  · exact .inr ⟨position, index, same, stored, droppable⟩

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
    cases second : stored.zipIdx.forM fun (object, position) => checkRenamedObject context stored position object (request.env.forDefinition stored) with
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
    {env : ReadEnvironment} (ok : resolveRenameTable context catalog tableName newName env = .ok (statement, after)) :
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
    {env : ReadEnvironment} (ok : resolveRenameColumn context catalog tableName column newName columnToken quoted env = .ok (statement, after)) :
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

/-! Equations for proving which parts of the catalog a rename preserves. -/

open Syntax

/-- A check edit preserves the constraint expression and may update its source and label.
Proof sketch: Expand the check update to expose the rewritten expression. -/
theorem CheckConstraint.rename_eq (target : LabelTarget) (style : RenameStyle) (new : Identifier)
    (check : CheckConstraint) :
    CheckConstraint.rename target style new check = (
      match check.source with
      | none => some check
      | some text => (text.rename target style new).map fun renamed =>
        { check with source := some renamed, label := dequoteLabel renamed.text }) := by rfl

/-- Only references to the old table name receive a new parent name.
Proof sketch: Reduce the parent edit to the table name test. -/
theorem ForeignKey.renameParent_eq (old new : Identifier) (key : ForeignKey) :
    ForeignKey.renameParent old new key = (
      if key.table.sameName old then { key with table := new } else key) := by rfl

/-- A column rename updates matching references for the named parent.
Proof sketch: Expand the column edit to expose the table and column tests. -/
theorem ForeignKey.renameParentColumn_eq (parent column new : Identifier) (key : ForeignKey) :
    ForeignKey.renameParentColumn parent column new key = (
      if key.table.sameName parent then
        { key with referenced := key.referenced.map fun name => if name.sameName column then new else name }
      else key) := by rfl

/-- A foreign key edit reaches both column and table constraints.
Proof sketch: Expand the table update to see both lists of foreign keys. -/
theorem CatalogTable.mapForeignKeys_eq (change : ForeignKey → ForeignKey) (table : CatalogTable) :
    CatalogTable.mapForeignKeys change table = (
      { table with
        columns := table.columns.map fun column => { column with foreignKeys := column.foreignKeys.map change },
        foreignKeys := table.foreignKeys.map change }) := by rfl

/-- A successful check rewrite collects all column and table checks. -/
theorem CatalogTable.renameChecks_eq (target : LabelTarget) (style : RenameStyle) (new : Identifier)
    (table : CatalogTable) :
    CatalogTable.renameChecks target style new table = (do
      let columns ← table.columns.mapM fun column => do
        let checks ← column.checks.mapM (·.rename target style new)
        pure { column with checks }
      let checks ← table.checks.mapM (·.rename target style new)
      pure { table with columns, checks }) := by rfl

/-- Only the column at the requested position receives the new name.
Proof sketch: Reduce the update to the indexed column edit. -/
theorem CatalogTable.renameColumnAt_eq (index : Nat) (new : Identifier) (table : CatalogTable) :
    CatalogTable.renameColumnAt index new table = (
      { table with columns := table.columns.modify index fun column => { column with name := new } }) := by rfl

/-- A table rename updates checks and references to the table itself.
Proof sketch: Expand the table rename to expose its check and foreign key updates. -/
theorem CatalogTable.renamedTable_eq (old new : Identifier) (table : CatalogTable) :
    CatalogTable.renamedTable old new table = (
      (table.renameChecks .table .table new).map (·.mapForeignKeys (ForeignKey.renameParent old new))) := by rfl

/-- A column rename updates checks, its declaration, self references and quoting.
Proof sketch: Expand the column rename to expose its local and referencing edits. -/
theorem CatalogTable.renamedColumn_eq (tableName : Identifier) (index : Nat) (old new : Identifier) (quoted : Bool)
    (table : CatalogTable) :
    CatalogTable.renamedColumn tableName index old new quoted table = (
      (((table.renameChecks (.column index) (.column quoted) new).map (·.renameColumnAt index new)).map
        (·.mapForeignKeys (ForeignKey.renameParentColumn tableName old new))).map
        fun renamed => { renamed with quotedRename := renamed.quotedRename || quoted }) := by rfl

/-- The rename target selects the foreign key edit for dependent tables.
Proof sketch: Split the edit by the request constructor in the definition. -/
theorem RenameRequest.foreignKeyChange_eq (request : RenameRequest) (oldTable oldColumn : Identifier) :
    RenameRequest.foreignKeyChange request oldTable oldColumn = (
      match request.target with
      | .table _ => ForeignKey.renameParent oldTable request.new
      | .column _ _ => ForeignKey.renameParentColumn oldTable oldColumn request.new) := by rfl

/-- The requested style determines which edits apply to the target table. -/
theorem RenameRequest.renameOwnTable_eq (request : RenameRequest) (oldTable oldColumn : Identifier)
    (table : CatalogTable) :
    RenameRequest.renameOwnTable request oldTable oldColumn table = (
      match request.target, request.style with
      | .table _, _ => table.renamedTable oldTable request.new
      | .column _ index, .column quoted => table.renamedColumn oldTable index oldColumn request.new quoted
      | .column _ _, .table => none) := by rfl

/-- A catalog rename dispatches by entry kind and target position. -/
theorem renameObject_eq (context : ResolveContext) (catalog : Catalog) (request : RenameRequest)
    (oldTable oldColumn : Identifier) (position : Nat) (object : CatalogObject) :
    renameObject context catalog request oldTable oldColumn position object = (
      match object.entry with
      | .table table =>
        if table.hasLooseQuote && request.target.isColumn then throw (.restricted .alterRename)
        else if position == request.target.position then
          match request.renameOwnTable oldTable oldColumn table with
          | some renamed => pure { name := match request.target with
              | .table _ => request.new
              | .column _ _ => object.name, entry := .table renamed }
          | none => throw (.restricted .alterRename)
        else pure { object with entry := .table (table.mapForeignKeys (request.foreignKeyChange oldTable oldColumn)) }
      | .index _ => pure object
      | .view view => (fun renamed => { object with entry := .view renamed }) <$>
          renameView context catalog request object.name view
      | .trigger trigger => (fun renamed => { object with entry := .trigger renamed }) <$>
          renameTrigger context catalog request oldColumn position object.name trigger) := by rfl

/-- A successful catalog rename returns the edited objects after validating dependencies and limits.
Proof sketch: Unfold the catalog operation to expose its checks and mapped edit. -/
theorem renameCatalog_eq (context : ResolveContext) (catalog : Catalog) (request : RenameRequest)
    (oldTable oldColumn : Identifier) :
    renameCatalog context catalog request oldTable oldColumn = (do
      let renamed ← catalog.zipIdx.mapM fun (object, position) =>
        renameObject context catalog request oldTable oldColumn position object
      renamed.zipIdx.forM fun (object, position) => checkRenamedObject context renamed position object (request.env.forDefinition renamed)
      if Catalog.supported context.profile.limits renamed then pure renamed else throw (.restricted .alterRename)) := by rfl

end Belay.Sqlite.Model
