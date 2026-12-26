module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Errors

public section

set_option doc.verso true

/-! Choose a catalog before interpreting any position in it. -/

namespace Belay.Sqlite.Model

/-- Search one namespace. Unqualified misses finish in MAIN, where local
resolution handles missing objects and IF EXISTS. An unknown explicit
schema never falls back to another slot. -/
def objectOwner (catalogs : Schemas Catalog) (schema : Option Identifier)
    (owns : Catalog → Bool) : Option SchemaId :=
  match schema with
  | some name => catalogs.named name
  | none =>
    if owns catalogs.temp then some .temp
    else if owns catalogs.main then some .main
    else match catalogs.attached.find? (fun a => owns a.value) with
      | some a => some (.attached a.slot)
      | none => some .main

/-- Tables and views shadow one another, even for an operation that
ultimately requires a physical table. An index does not shadow a table. -/
def relationOwner (catalogs : Schemas Catalog) (schema : Option Identifier)
    (name : Identifier) : Option SchemaId :=
  objectOwner catalogs schema fun c =>
    match c.find name with
    | some (_, { entry := .table _, .. }) | some (_, { entry := .view _, .. }) => true
    | _ => false

/-- Resolve a named FROM source after considering lexical bindings. -/
def tableOwner (catalogs : Schemas Catalog) (reference : Syntax.TableReference) : Option SchemaId :=
  relationOwner catalogs reference.schema reference.table

/-- Resolve an explicit database on a definition or pragma. -/
def definitionOwner (catalogs : Schemas Catalog) (schema : Option Identifier)
    (fallback : SchemaId := .main) : Except PrepareError SchemaId :=
  match schema with
  | none => .ok fallback
  | some name => match catalogs.named name with
    | some slot => .ok slot
    | none => .error (.unknownDatabase name)

/-- Creating a persistent object defaults to MAIN, even with an existing
TEMP object. SQLite accepts TEMP TABLE temp.t and TEMP VIEW temp.v. -/
def createRelationOwner (catalogs : Schemas Catalog) (schema temporary : Option Identifier) :
    Except PrepareError SchemaId := do
  let owner ← definitionOwner catalogs schema (if temporary.isSome then .temp else .main)
  if temporary.isSome && owner != .temp then throw .temporaryQualified
  return owner

/-- SQLite retains the written qualifier on a missing object. A target
fixed by a persistent index or trigger instead uses the canonical name. -/
def objectSpelling (schema : Option Identifier) (name : Identifier) : Identifier :=
  match schema with
  | none => name
  | some owner => ⟨owner.bytes ++ [46] ++ name.bytes⟩

/-- Missing destination errors use the spelling of the target. An error
from an independently resolved subquery already names its own source. -/
def Syntax.Statement.destinationError (statement : Syntax.Statement) (slot : SchemaId)
    (error : PrepareError) : PrepareError :=
  let canonical := match slot with
    | .main => some Schemas.mainName
    | .temp => some Schemas.tempName
    | .attached _ => none
  let missing := fun name schema =>
    if let .noSuchTable absent := error then
      if absent.sameName name then PrepareError.noSuchTable (objectSpelling schema name) else error
    else error
  match statement with
  | .dropIndex name _ schema =>
    if let .noSuchIndex _ := error then .noSuchIndex (objectSpelling schema name) else error
  | .dropTrigger name _ schema =>
    if let .noSuchTrigger _ := error then .noSuchTrigger (objectSpelling schema name) else error
  | .dropView name _ schema =>
    if let .noSuchView _ := error then .noSuchView (objectSpelling schema name) else error
  | .insert table _ _ _ _ _ _ schema | .insertSelect table _ _ _ _ _ schema
  | .update table _ _ _ _ _ schema | .delete table _ _ _ _ schema
  | .addColumn table _ schema | .renameTable table _ schema
  | .renameColumn table _ _ _ _ schema | .dropColumn table _ _ schema
  | .dropTable table _ schema => missing table schema
  | .createIndex _ _ table .. => missing table (if slot == .temp then none else canonical)
  | .createTrigger _ _ _ _ table _ _ _ _ target =>
    missing table (if slot == .temp then target else canonical)
  | .pragma (.foreignKeyCheck (some table)) (some _) | .pragma (.check _ _ (some table)) (some _) =>
    missing table canonical
  | .pragma .. | .select .. | .createTableAs .. | .createTable .. | .createView ..
  | .begin _ | .commit | .rollback => error

/-- An unqualified trigger on a TEMP table becomes temporary. An explicit
persistent owner fixes the target lookup even if TEMP shadows the table.
A TEMP trigger can name an object in a different database. -/
def triggerOwners (catalogs : Schemas Catalog) (name table : Identifier)
    (schema temporary targetSchema : Option Identifier) : Except PrepareError (SchemaId × SchemaId) := do
  if temporary.isSome && schema.isSome then throw .temporaryTriggerQualified
  let target := relationOwner catalogs targetSchema table
  let implicitTemp := target == some .temp &&
    ((catalogs.temp.findTable table).isSome || (catalogs.temp.findView table).isSome)
  let owner ← definitionOwner catalogs schema (if temporary.isSome || implicitTemp then .temp else .main)
  if owner != .temp then
    if let some written := targetSchema then
      if target != some owner then throw (.foreignSchema false name written)
    return (owner, owner)
  let some slot := target | throw (.noSuchTable (objectSpelling targetSchema table))
  return (owner, slot)

/-- The catalog used by a pragma with one table argument. A check over
all schemas is expanded separately. Settings belong to the connection,
even when a schema qualifier must be validated. -/
def pragmaOwner (catalogs : Schemas Catalog) (schema : Option Identifier)
    (pragma : Syntax.Pragma) : Except PrepareError SchemaId :=
  match pragma with
  | .tableInfo name | .foreignKeyList name | .check _ _ (some name) | .foreignKeyCheck (some name) =>
    definitionOwner catalogs schema ((relationOwner catalogs none name).getD .main)
  | .setting .. | .check _ _ none | .foreignKeyCheck none => definitionOwner catalogs schema

/-- Choose the destination for a statement. SELECT chooses each source
independently. Transaction control and statements without a target use
MAIN as the local context. An absent destination is an IF EXISTS no-op
in an unknown schema. -/
def statementOwner (catalogs : Schemas Catalog) (statement : Syntax.Statement) :
    Except PrepareError (Option SchemaId) := do
  match statement with
  | .createTableAs _ _ _ _ schema temporary
  | .createTable _ _ _ _ _ schema temporary | .createView _ _ _ _ _ schema temporary =>
    return some (← createRelationOwner catalogs schema temporary)
  | .createIndex _ _ table _ _ _ schema =>
    return some (← definitionOwner catalogs schema ((relationOwner catalogs none table).getD .main))
  | .createTrigger name _ _ _ table _ _ schema temporary targetSchema =>
    return some (← triggerOwners catalogs name table schema temporary targetSchema).1
  | .dropIndex name ifExists schema =>
    let slot := objectOwner catalogs schema fun c => match c.find name with
      | some (_, { entry := .index _, .. }) => true
      | _ => false
    if slot.isNone && !ifExists then throw (.noSuchIndex (objectSpelling schema name))
    return slot
  | .dropTrigger name ifExists schema =>
    let slot := objectOwner catalogs schema fun c => (c.findTrigger name).isSome
    if slot.isNone && !ifExists then throw (.noSuchTrigger (objectSpelling schema name))
    return slot
  | .dropTable name ifExists schema | .dropView name ifExists schema =>
    let slot := relationOwner catalogs schema name
    if slot.isNone && !ifExists then
      if let .dropView .. := statement then throw (.noSuchView (objectSpelling schema name))
      throw (.noSuchTable (objectSpelling schema name))
    return slot
  | .insert table _ _ _ _ _ _ schema | .insertSelect table _ _ _ _ _ schema
  | .update table _ _ _ _ _ schema | .delete table _ _ _ _ schema
  | .addColumn table _ schema | .renameTable table _ schema
  | .renameColumn table _ _ _ _ schema | .dropColumn table _ _ schema =>
    let some slot := relationOwner catalogs schema table | throw (.noSuchTable (objectSpelling schema table))
    return some slot
  | .pragma pragma schema => return some (← pragmaOwner catalogs schema pragma)
  | .select .. | .begin _ | .commit | .rollback => return some .main

end Belay.Sqlite.Model
