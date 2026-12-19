import Belay.Sqlite.Native.Text
import Belay

set_option doc.verso true

/-! Read schema definitions in catalog order. Execute only the checked declarations in the model. -/

namespace Belay.Sqlite

/-- Why import stopped. For example, a missing file gives {lit}`native`. Use the exception
interface if the caller handles all three cases together. -/
inductive ImportError where
  /-- Damaged image or inconsistent catalog. Check the original file. -/
  | invalid (message : String)
  /-- SQLite features outside the importer's current scope. Check the named object. -/
  | unsupported (message : String)
  /-- Reader or file access failure. Check the path, permissions and resources. -/
  | native (message : String)
  deriving Repr

instance : ToString ImportError where
  toString
    | .invalid msg => s!"Invalid SQLite image. {msg}"
    | .unsupported msg => s!"Unsupported SQLite database. {msg}"
    | .native msg => s!"SQLite reader failed. {msg}"

namespace Native
open Model

/-- Import can decline a database even when SQLite can read it. -/
abbrev ImportM := ExceptT ImportError IO


/-- Object names and definitions must pass through the SQL parser without byte loss. -/
def schemaText (stmt : SQLite.Stmt) (column : Int32) : ImportM String := do
  unless (← stmt.columnType column) == .text do
    throw (.invalid "Expected text in the schema. Check sqlite_schema.")
  let some text := String.fromUTF8? (← textBytes stmt column)
    | throw (.unsupported "Use UTF-8 schema text.")
  if text.contains '\x00' then throw (.invalid "Remove the zero byte from the schema text.")
  return text

/-- Require the declaration to create the very object that SQLite reports. -/
private def matchesObject (kind name owner : String) (statement : Model.Syntax.Statement) : Bool :=
  let id := Model.Identifier.ofString name
  let target := Model.Identifier.ofString owner
  match statement with
  | .createTable n .. => kind == "table" && id == n && name == owner
  | .createView n .. => kind == "view" && id == n && name == owner
  | .createIndex n _ table .. => kind == "index" && id == n && target.sameName table
  | .createTrigger n _ _ _ table .. => kind == "trigger" && id == n && target.sameName table
  | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn ..
  | .dropTable .. | .dropView .. | .dropIndex .. | .dropTrigger ..
  | .begin | .commit | .rollback | .insert .. | .insertSelect .. | .update ..
  | .delete .. | .select .. | .pragma .. => false

/-- Rebuild the catalog of the pinned profile. Constraint indexes come from their tables.
Check their names and owners separately because SQLite stores no SQL for them. -/
def catalog (db : SQLite) : ImportM Catalog := do
  -- The model interprets conversions between TEXT and BLOB in UTF-8.
  let encoding ← db.prepare "PRAGMA main.encoding"
  unless (← encoding.step) && (← schemaText encoding 0) == "UTF-8" do
    throw (.unsupported "Use a UTF-8 database to preserve TEXT and BLOB conversions.")
  let .ok grammar := selectGrammar (← loadedMetadata) {
    version := Profile.pinned.release, sourceId := Profile.pinned.sourceId }
    | throw (.native "Load the parser for the model's SQLite release.")
  let schema ← db.prepare "SELECT type, name, tbl_name, sql FROM main.sqlite_schema ORDER BY rowid"
  let mut conn := Database.empty.raw.connection Counters.newConnection
  let mut implicit := []
  while ← schema.step do
    let kind ← schemaText schema 0
    let name ← schemaText schema 1
    let owner ← schemaText schema 2
    if kind == "index" && (← schema.columnType 3) == .null then
      implicit := (Model.Identifier.ofString owner, Model.Identifier.ofString name) :: implicit
      continue
    let ddl ← schemaText schema 3
    let parsed ← Translation.translate grammar ddl.toUTF8
    let .ok items := parsed
      | throw (.unsupported s!"Check the definition of {name} against the supported SQL syntax.")
    let [item] := items.toList | throw (.invalid s!"Expected one definition for {name}. Check the schema.")
    unless item.parameters.isEmpty && matchesObject kind name owner item.statement.value do
      throw (.invalid s!"Check the name, kind and owner in the definition of {name}.")
    let step := runScriptStep runContext none 0 conn item.statement.value []
    let .continued (.done _) next [] := step
      | throw (.unsupported s!"Cannot reconstruct {name}. Check its definition and dependencies.")
    unless next.state.database.catalog.length == conn.state.database.catalog.length + 1 do
      throw (.invalid s!"Expected one new schema object for {name}. Check for duplicate names.")
    conn := next
  let result := conn.state.database.catalog
  for obj in result do
    if let .table shape := obj.entry then
      for idx in shape.constraintIndexes obj.name do
        let key := (obj.name, idx.name)
        unless implicit.contains key do
          throw (.invalid s!"Missing implicit index. Check the constraints of {obj.name.text}.")
        implicit := implicit.erase key
  if let (owner, idx) :: _ := implicit then
    throw (.invalid s!"Unexpected implicit index {idx.text}. Check the constraints of {owner.text}.")
  return result

end Native
end Belay.Sqlite
