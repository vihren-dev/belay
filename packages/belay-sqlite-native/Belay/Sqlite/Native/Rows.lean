import Belay.Sqlite.Native.Schema

set_option doc.verso true

/-! Read stored cells without applying INSERT affinity, generating keys or firing triggers. -/

namespace Belay.Sqlite.Native
open Model

/-- Double quotes inside a schema name must stay inside one SQL identifier. -/
private def quoted (name : String) : String :=
  "\"" ++ name.replace "\"" "\"\"" ++ "\""

/-- Read the storage class first. SQLite can convert the value when a getter runs. -/
private def cell (stmt : SQLite.Stmt) (i : Int32) : ImportM Model.Value := do
  match ← stmt.columnType i with
  | .null => return .null
  | .integer => return .integer (← stmt.columnInt64 i).toInt
  | .float => return .real (← stmt.columnDouble i).toBits
  | .text => return .text (← textBytes stmt i).toList
  | .blob => return .blob (← stmt.columnBlob i).toList

/-- Compare the native column order with the order in which the model will read cells.
Reject generated columns before asking SQLite to evaluate them. -/
private def columns (db : SQLite) (name : String) (shape : CatalogTable) : ImportM Unit := do
  if shape.withoutRowid then throw (.unsupported s!"Use a rowid table for {name}.")
  let info ← db.prepare s!"PRAGMA main.table_xinfo({quoted name})"
  for col in shape.columns, pos in [:shape.columns.length] do
    unless ← info.step do throw (.invalid s!"Missing column in {name}. Check the table definition.")
    let field ← schemaText info 1
    let dtype ← schemaText info 2
    let required := (← info.columnInt64 3) != 0
    let pk := (shape.primaryKey.idxOf? pos).map (· + 1) |>.getD 0
    if col.generated.isSome || (← info.columnInt64 6) != 0 then
      throw (.unsupported s!"Use ordinary stored columns for {name}.{field}.")
    unless col.name == Model.Identifier.ofString field && col.notNull == required &&
        (← info.columnInt64 5).toInt == Int.ofNat pk &&
        normalizeIdentifier (col.declaredType.getD "") == normalizeIdentifier dtype do
      throw (.unsupported s!"Check the column definition of {name}.{field} against the model.")
  if ← info.step then throw (.invalid s!"Unexpected columns in {name}. Check the schema.")

/-- Use two scans in the same transaction so a full-width table still fits SQLite's column limit.
The physical rowid orders both cursors even if a table has no declared key. -/
private def rows (db : SQLite) (name : String) (shape : CatalogTable) : ImportM (List Row) := do
  columns db name shape
  -- The DDL resolver excludes columns named rowid, _rowid_ or oid.
  if shape.columns.any (fun col => rowidName col.name) then
    throw (.unsupported s!"Use a table without shadowed rowid aliases for {name}.")
  let fromTable := s!"FROM main.{quoted name} NOT INDEXED ORDER BY rowid"
  let ids ← db.prepare s!"SELECT rowid {fromTable}"
  let data ← db.prepare s!"SELECT * {fromTable}"
  unless data.columnCount.toNat == shape.columns.length do
    throw (.invalid s!"SQLite returns {data.columnCount} columns for {name}, the model expects {shape.columns.length}. Check the schema.")
  let mut result : Array Row := #[]
  while ← data.step do
    unless (← ids.step) && (← ids.columnType 0) == .integer do
      throw (.invalid s!"Missing integer rowid. Check {name}.")
    let id := (← ids.columnInt64 0).toInt
    if let some prev := result.back? then
      unless prev.rowid < id do throw (.invalid s!"Rowid {id} does not follow {prev.rowid} in {name}. Check the table.")
    let mut values := #[]
    for i in [:data.columnCount.toNat] do
      values := values.push (← cell data (Int32.ofInt i))
    if let some alias := shape.rowidAlias then
      unless values[alias]? == some (.integer id) do
        throw (.invalid s!"The INTEGER PRIMARY KEY in {name} differs from rowid {id}. Check the stored key.")
    result := result.push ⟨id, values.toList⟩
  if ← ids.step then throw (.invalid s!"Unexpected rowid. Check {name}.")
  return result.toList

/-- Each surviving automatic table can have one nonnegative high-water mark.
Deletion can leave the mark above every live key. An UPDATE can move a key above the mark. -/
private def checkSequence (objects : Catalog) (data : List Model.Row) : ImportM Unit := do
  let owners := objects.filterMap fun obj => match obj.entry with
    | .table shape => if shape.autoIncrement then some obj.name.bytes else none
    | _ => none
  let mut remaining := owners
  for row in data do
    let [.text name, .integer mark] := row.values
      | throw (.unsupported s!"Expected a text name and an integer mark at sqlite_sequence rowid {row.rowid}.")
    unless owners.contains name do
      throw (.unsupported s!"Unknown owner at sqlite_sequence rowid {row.rowid}. Check the table name.")
    let owner := Model.Identifier.text ⟨name⟩
    if mark < 0 then
      throw (.unsupported s!"Negative mark for {owner} at sqlite_sequence rowid {row.rowid}. Use a nonnegative integer.")
    unless remaining.contains name do
      throw (.unsupported s!"Duplicate {owner} at sqlite_sequence rowid {row.rowid}. Use one mark per table.")
    remaining := remaining.erase name

/-- Construct the ordinary public database with its proof of validity under the pinned profile.
No assumption about the statements that produced the file is needed. -/
def database (db : SQLite) : ImportM Database := do
  let objects ← catalog db
  let mut stored := #[]
  for obj in objects do
    if let .table shape := obj.entry then
      let data ← rows db obj.name.text shape
      if obj.name == Catalog.sequenceName then checkSequence objects data
      stored := stored.push data
    else
      stored := stored.push []
  let raw : Database.Raw := ⟨objects, stored.toList⟩
  if valid : raw.Valid Profile.pinned then return ⟨raw, valid⟩
  throw (.unsupported "The imported database fails model validity. Check stored rows with PRAGMA integrity_check and PRAGMA foreign_key_check.")

end Belay.Sqlite.Native
