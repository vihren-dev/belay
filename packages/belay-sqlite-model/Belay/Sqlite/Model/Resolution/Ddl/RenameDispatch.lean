module

public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Ddl.RenameEdits
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Ddl.Drops
import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions

public section

set_option doc.verso true

/-! The catalog after ALTER TABLE RENAME TO and RENAME COLUMN (ADR 0019, D4), in the two passes of SQLite
3.51.0. The first pass rewrites every object in catalog order and fails with the first definition that does not
resolve ({lit}`error in view v: ...`). The second pass resolves every object of the rewritten catalog and fails
with the first that does not ({lit}`error in view v after rename: ...`, and for a table a duplicate column
name). A rename changes no row and no position, so the catalog after it has the objects of the catalog before
it at the same positions. -/

namespace Belay.Sqlite.Model

open Syntax

/-- The position of the table that the rename changes. -/
def RenameTarget.position : RenameTarget → Nat
  | .table position | .column position _ => position

/-- The change of a foreign key that a rename makes: a key whose parent is the renamed table names it with the
new name, or names the renamed column with the new name; {lit}`oldTable` and {lit}`oldColumn` are the names
before the rename. -/
def RenameRequest.foreignKeyChange (request : RenameRequest) (oldTable oldColumn : Identifier) :
    ForeignKey → ForeignKey :=
  match request.target with
  | .table _ => ForeignKey.renameParent oldTable request.new
  | .column _ _ => ForeignKey.renameParentColumn oldTable oldColumn request.new

/-- The renamed table itself: its CHECK texts, the name of the column and its foreign keys. -/
def RenameRequest.renameOwnTable (request : RenameRequest) (oldTable oldColumn : Identifier)
    (table : CatalogTable) : Option CatalogTable :=
  match request.target, request.style with
  | .table _, _ => table.renamedTable oldTable request.new
  | .column _ index, .column quoted => table.renamedColumn oldTable index oldColumn request.new quoted
  | .column _ _, .table => none

/-- One object of the catalog after the rename, in the first pass of SQLite. A table other than the renamed
one changes in the parent names of its foreign keys; an index reads its table by position and does not change.
A table with a double quote in a CHECK text that no name covers is a restriction of a column rename
({name}`CatalogTable.hasLooseQuote`): SQLite rewrites it to single quotes, which the model does not write. A table rename
leaves such a text as written. -/
def renameObject (context : ResolveContext) (catalog : Catalog) (request : RenameRequest)
    (oldTable oldColumn : Identifier) (position : Nat) (object : CatalogObject) :
    Except RenameFailure CatalogObject :=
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
      renameTrigger context catalog request oldColumn position object.name trigger

/-- Whether one object of the catalog after the rename is in order, in the second pass of SQLite: a view and
a trigger resolve, and a table has no two columns of one name. -/
def checkRenamedObject (context : ResolveContext) (catalog : Catalog) (position : Nat) (object : CatalogObject)
    (env : ReadEnvironment := {}) : Except RenameFailure Unit :=
  match object.entry with
  | .table table => match table.duplicateColumn? with
    | some column => throw (.prepare (.dependentObject .table object.name .afterRename (.expression (.duplicateColumn column))))
    | none => pure ()
  | .index _ => pure ()
  | .view view => checkView context catalog object.name .afterRename view env
  | .trigger trigger => checkTrigger context catalog position object.name .afterRename trigger env

/-- The catalog after the rename of the table or column of the request, or why SQLite or the model stops. The
catalog is also supported under the limits of the profile: a rename to a name that the model does not allow for
a column is a restriction. -/
def renameCatalog (context : ResolveContext) (catalog : Catalog) (request : RenameRequest)
    (oldTable oldColumn : Identifier) : Except RenameFailure Catalog := do
  let renamed ← catalog.zipIdx.mapM fun (object, position) =>
    renameObject context catalog request oldTable oldColumn position object
  renamed.zipIdx.forM fun (object, position) => checkRenamedObject context renamed position object (request.env.forDefinition renamed)
  if Catalog.supported context.profile.limits renamed then pure renamed else throw (.restricted .alterRename)

/-! Name resolution of ALTER TABLE RENAME TO and RENAME COLUMN. The prepare checks follow the order of
SQLite 3.51.0's {lit}`sqlite3AlterRenameTable` and {lit}`sqlite3AlterRenameColumn`, because SQLite
reports the first error it finds. A statement that passes them rewrites the catalog
({lit}`renameCatalog`): its resolved form is {lit}`Resolved.Statement.rewrite` with the new catalog. When the
rewrite fails, the statement is a prepare error of SQLite, or the model restriction
{lit}`RestrictionKind.alterRename` for a rewrite that the model cannot describe. -/

/-- The table or view that {lit}`sqlite3LocateTableItem` finds for a name: its catalog position and object.
An index or trigger of that name is not found. -/
def Catalog.alterTarget (catalog : Catalog) (name : Identifier) : Option (Nat × CatalogObject) :=
  match catalog.find name with
  | some (position, object) => match object.entry with
    | .table _ | .view _ => some (position, object)
    | .index _ | .trigger _ => none
  | none => none

/-- Whether a table of the catalog has an index of a UNIQUE or PRIMARY KEY constraint with the name
({name}`autoindexName`), compared with ASCII case ignored. SQLite keeps these indexes in the name space
of tables and indexes, also the one of a {lit}`WITHOUT ROWID` primary key, so a table cannot take their names. -/
def Catalog.constraintIndexTaken (catalog : Catalog) (name : Identifier) : Bool :=
  catalog.any fun object => match object.entry with
    | .table table => (List.range table.constraintKeys.length).any fun number =>
      (autoindexName object.name (number + 1)).sameName name
    | .view _ | .index _ | .trigger _ => false

/-- Whether SQLite finds a table or index with the name in the main database: a table, view or index of the
catalog, the schema table under {lit}`sqlite_master` or {lit}`sqlite_schema`, or the index of a constraint.
The schema table of the temp database is found under its names only when SQLite searches that database. -/
def Catalog.nameTaken (catalog : Catalog) (name : Identifier) : Bool :=
  (catalog.find name).isSome || name.sameName (name! "sqlite_master") || name.sameName (name! "sqlite_schema") ||
    catalog.constraintIndexTaken name

/-- Whether the name is taken in the database of the schema table that {name}`schemaTableName?` reports.
The model has no temp objects, so the temp database holds only its schema table, which SQLite finds under the
names of both schema tables; the main database holds the objects of the catalog. -/
def schemaNameTaken (catalog : Catalog) (reported newName : Identifier) : Bool :=
  if reported.sameName (name! "sqlite_temp_master") then (schemaTableName? newName).isSome
  else catalog.nameTaken newName

/-- The resolution of a rename that passed the checks of SQLite: the new catalog of {name}`renameCatalog` as a
rewrite, or the failure of the rewrite with the catalog unchanged. -/
def finishRename (context : ResolveContext) (catalog : Catalog) (request : RenameRequest)
    (oldTable oldColumn : Identifier) : StatementResolution :=
  match renameCatalog context catalog request oldTable oldColumn with
  | .ok renamed => .ok (.rewrite renamed, renamed)
  | .error failure => failure.resolution catalog

/-- Resolve ALTER TABLE RENAME TO. Path 0 is the table and path 1 the new name. The checks are, in this order:
the table or view exists, where a schema table is found under every name of it; no table, view or index
has the new name; the table is no system table; the new name is not reserved; the target is no view. Then the
catalog is rewritten ({name}`finishRename`). -/
def resolveRenameTable (context : ResolveContext) (catalog : Catalog) (tableName newName : Identifier)
    (env : ReadEnvironment := {}) : StatementResolution :=
  match schemaTableName? tableName with
  | some reported =>
    if schemaNameTaken catalog reported newName then prepareError catalog (.renameTargetTaken newName)
    else prepareError catalog (.expression (.tableMayNotBeAltered reported))
  | none => match catalog.alterTarget tableName with
    | none => prepareError catalog (.noSuchTable tableName)
    | some (position, target) =>
      if catalog.nameTaken newName then prepareError catalog (.renameTargetTaken newName)
      else if reservedName target.name then prepareError catalog (.expression (.tableMayNotBeAltered target.name))
      else if reservedName newName then prepareError catalog (.expression (.reservedName newName))
      else match target.entry with
        | .view _ => prepareError catalog (.viewNotAltered target.name)
        | .table _ => finishRename context catalog { target := .table position, new := newName, style := .table, env, schema := env.focus.getD .main }
            target.name target.name
        | .index _ | .trigger _ => restrict [] .alterRename

/-- Resolve ALTER TABLE RENAME COLUMN. Path 0 is the table, path 1 the column and path 2 the new name. The
checks are, in this order: the table or view exists, where a schema table is found under every name of it;
the table is no system table; the target is no view; the table has the column. Then the catalog is rewritten
({name}`finishRename`); {lit}`quoted` tells whether the new name was written with a quote. -/
def resolveRenameColumn (context : ResolveContext) (catalog : Catalog) (tableName column newName : Identifier)
    (columnToken : String) (quoted : Bool) (env : ReadEnvironment := {}) : StatementResolution :=
  match schemaTableName? tableName with
  | some reported => prepareError catalog (.expression (.tableMayNotBeAltered reported))
  | none => match catalog.alterTarget tableName with
    | none => prepareError catalog (.noSuchTable tableName)
    | some (position, target) =>
      if reservedName target.name then prepareError catalog (.expression (.tableMayNotBeAltered target.name))
      else match target.entry with
        | .view _ => prepareError catalog (.viewColumnsNotRenamed target.name)
        | .table table => match columnPosition table.columns column with
          | none => prepareError catalog (.renameNoSuchColumn columnToken)
          | some index => finishRename context catalog
              { target := .column position index, new := newName, style := .column quoted, env, schema := env.focus.getD .main } target.name
              ((table.columns[index]?.map (·.name)).getD column)
        | .index _ | .trigger _ => restrict [] .alterRename

end Belay.Sqlite.Model
