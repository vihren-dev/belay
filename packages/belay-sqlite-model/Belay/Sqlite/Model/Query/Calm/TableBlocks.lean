module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep

public section

set_option doc.verso true

/-! The tables that a check pragma walks (ADR 0019, D2): the catalog positions that it checks,
and the items, such as rows or failures, of each table that gives items. Without a table name,
SQLite walks the tables in the order of its schema hash table, which the model does not
describe, so a pragma gives an exact output only when at most one table gives items. -/

namespace Belay.Sqlite.Model

/-- The catalog positions that a check pragma checks: the position {lit}`table`, or every
position with {lean}`(none : Option Nat)`. -/
def Database.checkPositions (database : Database) : Option Nat → List Nat
  | some position => [position]
  | none => List.range database.catalog.length

/-- The items of each table at the positions that gives items ({lit}`items`), in the order of
the positions. A position without a table gives none. -/
def Database.blocks {α : Type} (database : Database) (positions : List Nat) (items : Nat → Table → List α) :
    List (List α) :=
  positions.filterMap fun position => (database.table position).bind fun table =>
    match items position table with
    | [] => none
    | found => some found

end Belay.Sqlite.Model
