module

public import BelaySqliteDomain.Write.AutomaticKeys
public import BelaySqliteDomain.Write.Types -- shake: keep

@[expose] public section

set_option doc.verso true

/-! Update the sequence table on schema changes. -/

namespace Belay.Sqlite.Model

/-- Remove entries owned by dropped automatic tables. A dropped trigger can
have the same name as a retained table, so check the object kind too. -/
def Catalog.dropEntry (catalog : Catalog) (positions : List Nat) (owner : Value) : Option Value :=
  if positions.any fun position =>
      (catalog.tableAt position).any (·.autoIncrement) &&
        catalog[position]?.any (fun object => owner == .text object.name.bytes)
  then none else some owner

/-- A table rename keeps its position. Carry its exact new spelling into
the matching sequence row. A column rename leaves that spelling alone. -/
def Catalog.renameEntry (catalog renamed : Catalog) (owner : Value) : Option Value :=
  let changed := catalog.zipIdx.findSome? fun (object, position) => do
    guard ((catalog.tableAt position).any (·.autoIncrement) && owner == .text object.name.bytes)
    return Value.text (← renamed[position]?).name.bytes
  some (changed.getD owner)

/-- Apply a change of ownership to the shared internal table after a schema
change. Retain the rowids and marks. Leave a noncanonical client-supplied
table alone when a write would violate its storage constraints. The SQLite
sequence table has no keys. References to it are mismatches, so they do
not block an edit of a canonical table. -/
def Database.editSequence (database : Database) (edit : Value → Option Value) : Database :=
  match database.catalog.findTable Catalog.sequenceName with
  | none => database
  | some (position, shape) =>
    match database.table position with
    | none => database
    | some table =>
      let rows := table.rows.filterMap fun row => match row.values with
        | [owner, high] => (edit owner).map fun value => { row with values := [value, high] }
        | _ => some row
      let next := { table with rows }
      if shape == Catalog.sequenceTable && database.catalog.outsideLinks position &&
          (LiteralData.constraints (database.catalog.uniqueKeys position table.shape) next &&
           LiteralData.rowidsDistinct next) && rows.all (LiteralData.rowAdmitted table.shape) then
        database.setRows position rows
      else database

/-- Drop the requested objects and remove their sequence entries. -/
def Database.dropWithSequence (database : Database) (positions : List Nat) : Database :=
  (database.drop positions).editSequence (database.catalog.dropEntry positions)

/-- Install a renamed catalog and retain the sequence marks under their new names. -/
def Database.renameWithSequence (database : Database) (renamed : Catalog) : Database :=
  ({ database with catalog := renamed } : Database).editSequence (database.catalog.renameEntry renamed)

end Belay.Sqlite.Model
