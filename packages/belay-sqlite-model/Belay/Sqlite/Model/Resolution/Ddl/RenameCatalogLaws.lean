module

public import Belay.Sqlite.Model.Resolution.Ddl.ResolveRenameDependents
public import Belay.Sqlite.Model.Resolution.Ddl.RenameChecks
import all Belay.Sqlite.Model.Resolution.Ddl.RenameChecks
public import Belay.Sqlite.Model.Resolution.Ddl.RenameTables
import all Belay.Sqlite.Model.Resolution.Ddl.RenameTables
public import Belay.Sqlite.Model.Resolution.Ddl.RenameCatalog
import all Belay.Sqlite.Model.Resolution.Ddl.RenameCatalog

public section

set_option doc.verso true

/-! Equations for proving which parts of the catalog a rename preserves. -/

namespace Belay.Sqlite.Model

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
      renamed.zipIdx.forM fun (object, position) => checkRenamedObject context renamed position object
      if Catalog.supported context.profile.limits renamed then pure renamed else throw (.restricted .alterRename)) := by rfl

end Belay.Sqlite.Model
