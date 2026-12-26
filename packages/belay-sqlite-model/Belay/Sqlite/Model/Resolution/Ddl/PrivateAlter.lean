module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Ddl.RenameEdits
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Ddl.ColumnChanges
import Belay.Sqlite.Model.Resolution.Ddl.RenameDispatch
import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions

public section

set_option doc.verso true

/-! TEMP definitions affected by ALTER on MAIN. -/

namespace Belay.Sqlite.Model

/-- SQLite's table rename edits a trigger step destination by spelling.
Its expressions and SELECT sources still use their resolved origins. -/
def Syntax.BodyStatement.renameDestination (old new : Identifier) (body : Syntax.BodyStatement) :
    Syntax.BodyStatement :=
  let replace := fun (name : Identifier) => if name.sameName old then new else name
  match body with
  | .insert table columns rows conflicts policy queries =>
    .insert (replace table) columns rows conflicts policy queries
  | .update table assignments filter queries => .update (replace table) assignments filter queries
  | .delete table filter queries => .delete (replace table) filter queries
  | .select .. => body

/-- Only views and triggers in TEMP can depend on MAIN. Positions of
tables and indexes in the two catalogs are unrelated. -/
def renamePrivateObject (context : ResolveContext) (temp : Catalog) (request : RenameRequest)
    (table column : Identifier) (position : Nat) (object : CatalogObject) :
    Except RenameFailure CatalogObject := do
  match object.entry with
  | .table _ | .index _ => return object
  | .view view =>
    let edited ← renameView context temp request object.name view
    return { object with entry := .view edited }
  | .trigger trigger =>
    let edited ← renameTrigger context temp request column position object.name trigger
    let body := match request.target with
      | .table _ => edited.body.map (Syntax.BodyStatement.renameDestination table request.new)
      | .column .. => edited.body
    return { object with entry := .trigger { edited with body } }

/-- Resolve references before editing and verify the resulting definitions
against both updated catalogs. Any failure cancels the entire rename. -/
def renamePrivate (context : ResolveContext) (catalogs : Schemas Catalog) (after : Catalog)
    (target : RenameTarget) (style : Syntax.RenameStyle) (table column new : Identifier) :
    Except RenameFailure Catalog := do
  let request : RenameRequest := { target, new, style, env := ReadEnvironment.forWrite catalogs .temp }
  let edited ← catalogs.temp.zipIdx.mapM fun (object, position) =>
    renamePrivateObject context catalogs.temp request table column position object
  let some updated := (catalogs.replace .main after).bind (·.replace .temp edited) | throw (.restricted .alterRename)
  let env := ReadEnvironment.forWrite updated .temp
  edited.zipIdx.forM fun (object, position) => checkRenamedObject context edited position object env
  return edited

/-- Recheck private dependencies both before and after a column removal.
The edited MAIN table cannot delete columns from a TEMP table. -/
def checkPrivateDrop (context : ResolveContext) (catalogs : Schemas Catalog) (after : Catalog) :
    Except RenameFailure Unit := do
  let check := fun phase main =>
    let env := ReadEnvironment.forWrite ((catalogs.replace .main main).getD catalogs) .temp
    catalogs.temp.zipIdx.forM fun (object, position) =>
      checkLateObject context catalogs.temp phase position object env
  check .current catalogs.main
  check .afterDropColumn after

/-- A successful local ALTER supplies its projected MAIN catalog. Recover
the original target in the old catalog so that each edit uses old positions. -/
def privateAlter (context : ResolveContext) (catalogs : Schemas Catalog) (written : Syntax.Statement)
    (resolved : Resolved.Statement) : Except RenameFailure (Option Catalog) := do
  if catalogs.temp.isEmpty then return none
  match resolved with
  | .rewrite after =>
    match written with
    | .renameTable old new _ =>
      let some (position, _) := catalogs.main.findTable old | throw (.restricted .alterRename)
      return some (← renamePrivate context catalogs after (.table position) .table old old new)
    | .renameColumn table column new _ quoted _ =>
      let some (position, shape) := catalogs.main.findTable table | throw (.restricted .alterRename)
      let some index := columnPosition shape.columns column | throw (.restricted .alterRename)
      return some (← renamePrivate context catalogs after (.column position index) (.column quoted) table column new)
    | .createTableAs .. | .createTable .. | .createView .. | .createIndex .. | .createTrigger .. | .addColumn .. | .dropColumn ..
    | .dropTable .. | .dropView .. | .dropIndex .. | .dropTrigger .. | .begin .. | .rollback | .commit
    | .insert .. | .insertSelect .. | .update .. | .delete .. | .select .. | .pragma .. =>
      throw (.restricted .alterRename)
  | .dropColumn _ _ after =>
    checkPrivateDrop context catalogs after
    return none
  | .createView .. | .createTableAs .. | .createTable .. | .createIndex .. | .createTrigger .. | .addColumn .. | .drop ..
  | .begin | .commit | .rollback | .insert .. | .update .. | .upsert .. | .insertSelect .. | .delete ..
  | .prepareError .. | .query .. | .setting .. => return none

end Belay.Sqlite.Model
