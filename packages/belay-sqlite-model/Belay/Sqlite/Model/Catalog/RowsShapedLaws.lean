module

public import Belay.Sqlite.Model.Catalog.CatalogDrop
public import Belay.Sqlite.Model.Catalog.DatabaseFacts
public import Belay.Sqlite.Model.Catalog.Catalog
public import Belay.Sqlite.Model.Catalog.ParentKeys
import all Belay.Sqlite.Model.Catalog.Database
import all Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.CatalogDrop
import all Belay.Sqlite.Model.Catalog.ParentKeys
import Belay.Sqlite.Model.Catalog.TableChangesLaws
import all Belay.Sqlite.Model.Catalog.DropPositionLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every catalog, position and column, {name}`Catalog.addColumn` keeps the number of
catalog objects. -/
theorem Catalog.length_addColumn (catalog : Catalog) (position : Nat) (column : CatalogColumn) :
    (catalog.addColumn position column).length = catalog.length := by
  unfold Catalog.addColumn
  split <;> simp

/-- For every shaped database, position of a table and rows, the database after
{name}`Database.setRows` is shaped. Proof sketch: setting a row list keeps the number of row lists;
the position has a table, so the row lists at the positions without a table are the old ones. -/
theorem Database.RowsShaped.setRows {database : Database} (shaped : database.RowsShaped) {target : Nat}
    {table : Table} (found : database.table target = some table) (rows : List Row) :
    (database.setRows target rows).RowsShaped := by
  refine ⟨by simpa [Database.setRows] using shaped.1, fun position absent => ?_⟩
  have different : position ≠ target := by
    intro same
    subst same
    have none : database.catalog.tableAt position = none := absent
    simp [Database.table, none] at found
  simp only [Database.setRows, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm different)]
  simpa [List.getD_eq_getElem?_getD] using shaped.2 position absent

/-- For every shaped database and every catalog object, the database with the object appended to its
catalog and an empty row list appended to its rows is shaped. Proof sketch: both lists grow by one; the empty
row list does not change what {lit}`getD` reads ({name}`rows_getD_append_nil`), and the new position is
past the old row lists or below them. -/
theorem Database.RowsShaped.append {database : Database} (shaped : database.RowsShaped) (object : CatalogObject) :
    ({ catalog := database.catalog ++ [object], rows := database.rows ++ [[]] } : Database).RowsShaped := by
  refine ⟨by simp [shaped.1], fun position absent => ?_⟩
  change (database.rows ++ [[]]).getD position [] = []
  rw [rows_getD_append_nil]
  by_cases below : position < database.catalog.length
  · apply shaped.2 position
    change database.catalog.tableAt position = none
    unfold Catalog.tableAt at absent ⊢
    rwa [List.getElem?_append_left below] at absent
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by have := shaped.1; omega : database.rows.length ≤ position)]

/-- For every catalog, positions and kept position, the entry of {name}`Catalog.drop` at the new
position ({name}`keptBelow`) is a table exactly when the old entry is. Proof sketch: the kept entry
is the old entry after {name}`CatalogEntry.afterDrop`, which changes only an index. -/
theorem Catalog.tableAt_drop_kept (catalog : Catalog) {positions : List Nat} {old : Nat}
    (kept : !positions.contains old) :
    (catalog.drop positions).tableAt (keptBelow positions old) = catalog.tableAt old := by
  have entry : (catalog.drop positions)[keptBelow positions old]? =
      (catalog[old]?).map fun object => { object with entry := object.entry.afterDrop positions } := by
    simp only [Catalog.drop_eq_keptAfterDrop, List.getElem?_map, getElem?_keptAfterDrop _ _ kept]
  unfold Catalog.tableAt
  rw [entry]
  cases atOld : catalog[old]? with
  | none => rfl
  | some object =>
    rcases object with ⟨name, objectEntry⟩
    cases objectEntry <;> simp [CatalogEntry.afterDrop]

/-- For every shaped database and positions, the database after {name}`Database.drop` is shaped.
Proof sketch: both lists lose the same positions, so they keep the same length
({name}`length_keptAfterDrop`); a kept position without a table has the row list of its old position
({name}`getElem?_keptAfterDrop`, {name}`Catalog.tableAt_drop_kept`), and a position past the kept
row lists has none. -/
theorem Database.RowsShaped.drop {database : Database} (shaped : database.RowsShaped) (positions : List Nat) :
    (database.drop positions).RowsShaped := by
  refine ⟨?_, fun position absent => ?_⟩
  · change (keptAfterDrop positions database.rows).length = (database.catalog.drop positions).length
    rw [Catalog.drop_eq_keptAfterDrop, List.length_map, length_keptAfterDrop, length_keptAfterDrop, shaped.1]
  · by_cases inside : position < (keptAfterDrop positions database.rows).length
    · obtain ⟨old, kept, rfl⟩ := exists_keptBelow positions database.rows inside
      have oldRows : (database.drop positions).rows.getD (keptBelow positions old) [] = database.rows.getD old [] := by
        simp only [List.getD_eq_getElem?_getD, Database.drop_rows, getElem?_keptAfterDrop _ _ kept]
      rw [oldRows]
      apply shaped.2
      change (database.drop positions).catalog.tableAt (keptBelow positions old) = none at absent
      rwa [show (database.drop positions).catalog = database.catalog.drop positions from rfl,
        Catalog.tableAt_drop_kept _ kept] at absent
    · simp [List.getD_eq_getElem?_getD, Database.drop_rows, List.getElem?_eq_none (Nat.le_of_not_lt inside)]

/-- For every database and kept position, a drop keeps the whole table at its transported
position, or the absence of a table there. Proof sketch: the catalog table definition and its
row list both remain at the new position. -/
theorem Database.table_drop_kept (database : Database) (positions : List Nat) {position : Nat}
    (kept : !positions.contains position) :
    (database.drop positions).table (keptBelow positions position) = database.table position := by
  simp only [Database.table, Database.drop, Catalog.tableAt_drop_kept _ kept]
  have rows : (keptAfterDrop positions database.rows).getD (keptBelow positions position) [] =
      database.rows.getD position [] := by
    simp only [List.getD_eq_getElem?_getD, getElem?_keptAfterDrop _ _ kept]
  change (database.catalog.tableAt position).map (fun shape =>
      ({ shape, rows := (keptAfterDrop positions database.rows).getD (keptBelow positions position) [] } : Table)) = _
  rw [rows]

/-- For every database and set of positions, dropping the objects changes the
catalog by the same drop. Proof sketch: unfold the database operation. -/
theorem Database.drop_catalog (database : Database) (positions : List Nat) :
    (database.drop positions).catalog = database.catalog.drop positions := by rfl

/-- The database after is the database, or the database with other rows at the target, where the
target holds a table: for the given database, target and database after, at least one of these holds:
* the database after is the database;
* the database has a table at the target, and there is a list of rows such that the database after is
  {name}`Database.setRows` of the database with these rows at the target. -/
def Database.RowsOnlyAt (database : Database) (target : Nat) (after : Database) : Prop :=
  after = database ∨ ∃ table rows, database.table target = some table ∧ after = database.setRows target rows

/-- For every database, target and rows: if the database has a table at the target, the database with
other rows at the target is {name}`Database.RowsOnlyAt` of the database. Proof sketch: the second
case of the definition. -/
theorem Database.RowsOnlyAt.setRows {database : Database} {target : Nat} {table : Table}
    (found : database.table target = some table) (rows : List Row) :
    database.RowsOnlyAt target (database.setRows target rows) :=
  .inr ⟨table, rows, found, rfl⟩

/-- For every database, target and database after with {name}`Database.RowsOnlyAt`: the catalog of
the database after is the catalog of the database. Proof sketch: {name}`Database.setRows` keeps the
catalog. -/
theorem Database.RowsOnlyAt.catalog {database : Database} {target : Nat} {after : Database}
    (only : database.RowsOnlyAt target after) : after.catalog = database.catalog := by
  rcases only with rfl | ⟨_, _, _, rfl⟩ <;> rfl

/-- For every shaped database, target and database after with {name}`Database.RowsOnlyAt`: the database
after is shaped. Proof sketch: {name}`Database.RowsShaped.setRows` for the second case. -/
theorem Database.RowsOnlyAt.shaped {database : Database} {target : Nat} {after : Database}
    (only : database.RowsOnlyAt target after) (shaped : database.RowsShaped) : after.RowsShaped := by
  rcases only with rfl | ⟨_, rows, found, rfl⟩
  · exact shaped
  · exact shaped.setRows found rows

/-- A row replacement either leaves the database unchanged or supplies rows for an
existing table. Proof sketch: expand the frame predicate. -/
theorem Database.rowsOnlyAt_iff (database : Database) (target : Nat) (after : Database) :
    database.RowsOnlyAt target after ↔ after = database ∨
      ∃ table rows, database.table target = some table ∧ after = database.setRows target rows := Iff.rfl

/-- Keeping the entire database leaves all positions unchanged.
Proof sketch: select the unchanged case. -/
theorem Database.RowsOnlyAt.refl (database : Database) (target : Nat) :
    database.RowsOnlyAt target database := .inl rfl

end Belay.Sqlite.Model
