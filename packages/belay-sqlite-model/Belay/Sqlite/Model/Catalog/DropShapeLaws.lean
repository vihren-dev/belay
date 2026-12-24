module

public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
public import Belay.Sqlite.Model.Catalog.DropKeyLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Catalog.IndexSupportLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.DatabaseData
import all Belay.Sqlite.Model.Catalog.DropKeyLaws

public section

set_option doc.verso true

/-! Kept indexes and triggers require their tables to survive a drop. -/

namespace Belay.Sqlite.Model

/-- A drop is closed when neither a retained index nor a retained trigger
points at a removed table. These are the two parts of the definition.
Proof sketch: Pair the hypotheses for retained indexes and triggers. -/
theorem Catalog.DropClosed.of_kept {catalog : Catalog} {positions : List Nat}
    (indexes : ∀ place object index, catalog[place]? = some object → object.entry = .index index →
      place ∉ positions → index.table ∉ positions)
    (triggers : ∀ place object trigger, catalog[place]? = some object → object.entry = .trigger trigger →
      place ∉ positions → trigger.temporary = false → ∀ found table, catalog.findTable trigger.table = some (found, table) → found ∉ positions) :
    catalog.DropClosed positions := ⟨indexes, triggers⟩

/-- For every valid catalog, place and index at the place: the object at the position of the table of the
index is a table. Proof sketch: a valid catalog supports its index, and the support of an index
requires a table at the position ({name}`Catalog.tableAt`). -/
theorem Catalog.Valid.indexTable {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    {place : Nat} {object : CatalogObject} {found : CatalogIndex} (atPlace : catalog[place]? = some object)
    (entry : object.entry = .index found) :
    ∃ owner table, catalog[found.table]? = some owner ∧ owner.entry = .table table := by
  have supported := valid.object (List.mem_of_getElem? atPlace)
  simp only [CatalogObject.supported, entry, Bool.and_eq_true] at supported
  unfold Catalog.tableAt at supported
  cases owner : catalog[found.table]? with
  | none => simp [owner] at supported
  | some owner' =>
    obtain ⟨ownerName, ownerEntry⟩ := owner'
    cases ownerEntry with
    | table table => exact ⟨_, table, rfl, rfl⟩
    | index _ | view _ => simp [owner] at supported
    | trigger _ => simp [owner] at supported

/-- For every valid catalog, position and object at the position whose entry is not a table: the
list of the position alone meets {name}`Catalog.DropClosed`. Proof sketch: the table of a kept index and
the table of a kept trigger are tables, and the position holds no table. -/
theorem Catalog.DropClosed.single {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    {position : Nat} {object : CatalogObject} (atPosition : catalog[position]? = some object)
    (notTable : ∀ table, object.entry ≠ .table table) : catalog.DropClosed [position] := by
  refine ⟨fun place other index atPlace entry _ member => ?_,
    fun place other trigger atPlace entry _ _ target owner hfind member => ?_⟩
  · obtain ⟨_, _, atTable, tableEntry⟩ := valid.indexTable atPlace entry
    rw [List.mem_singleton.mp member, atPosition] at atTable
    cases atTable
    exact notTable _ tableEntry
  · obtain ⟨found, atTarget, targetEntry, _⟩ := Catalog.findTable_some catalog _ target owner hfind
    rw [List.mem_singleton.mp member, atPosition] at atTarget
    cases atTarget
    exact notTable _ targetEntry

/-- A successful lookup gives the catalog object at the returned position.
Proof sketch: Take the object lookup from the successful position search. -/
theorem Catalog.object_of_find {catalog : Catalog} {name : Identifier} {position : Nat} {object : CatalogObject}
    (found : catalog.find name = some (position, object)) : catalog[position]? = some object :=
  ((findPosition_eq_some_iff _ _ _ _).mp found).1

/-- For every catalog, name, position and trigger that {name}`Catalog.findTrigger` finds: the object of the
catalog at the position is that trigger. Proof sketch: the search finds a numbered object that passes
the test, and a numbered object has the object at its number. -/
theorem Catalog.findTrigger_some {catalog : Catalog} {name : Identifier} {position : Nat}
    {trigger : CatalogTrigger} (found : catalog.findTrigger name = some (position, trigger)) :
    ∃ object, catalog[position]? = some object ∧ object.entry = .trigger trigger := by
  unfold Catalog.findTrigger at found
  obtain ⟨⟨object, place⟩, inside, passes⟩ := List.exists_of_findSome?_eq_some found
  have located := List.mem_zipIdx_iff_getElem?.mp inside
  simp only at located passes
  cases entry : object.entry with
  | table _ | view _ => simp [entry] at passes
  | index _ => simp [entry] at passes
  | trigger found =>
    simp only [entry] at passes
    split at passes <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at passes
    obtain ⟨rfl, rfl⟩ := passes
    exact ⟨object, located, entry⟩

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

/-! Tables found by name (ADR 0017, S6). A statement names a table, and the position of the table in
the catalog changes when an earlier object is dropped. A fact that has to survive such a change is
stated for the table that the name finds in each database, with the position that the lookup gives.
This module defines that lookup and shows that appending an object and dropping other objects keep
the table found by a name, with its rows. -/


/-- The table that a name finds in the database, with its catalog position: the first table, view or
index of that name in the catalog ({name}`Catalog.findTable`), when it is a table, with its stored rows.
For example, after {lit}`DROP TABLE customers` the name {lit}`sessions` finds the same table at position 0
instead of 1. -/
def Database.tableNamed (database : Database) (name : Identifier) : Option (Nat × Table) :=
  (database.catalog.findTable name).bind fun (position, _) => (database.table position).map (position, ·)

/-- For every database, name, position and catalog table that the lookup of the catalog finds: the name
finds the table of the database at that position, the catalog table with the stored rows of the position.
Proof sketch: unfold the lookup. -/
theorem Database.tableNamed_of_findTable {database : Database} {name : Identifier} {position : Nat}
    {shape : CatalogTable} (found : database.catalog.findTable name = some (position, shape)) :
    database.tableNamed name = (database.table position).map (position, ·) := by
  simp [Database.tableNamed, found]

/-- For every database, name, position and table that the name finds: the lookup of the catalog finds the
definition of the table at that position, and the database has the table there. Proof sketch: unfold the
lookup; the table comes from the position that the catalog gives. -/
theorem Database.tableNamed_some {database : Database} {name : Identifier} {position : Nat} {table : Table}
    (found : database.tableNamed name = some (position, table)) :
    database.catalog.findTable name = some (position, table.shape) ∧ database.table position = some table := by
  unfold Database.tableNamed at found
  cases lookup : database.catalog.findTable name with
  | none => simp [lookup] at found
  | some pair =>
    obtain ⟨place, shape⟩ := pair
    simp only [lookup, Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨stored, present, rfl, rfl⟩ := found
    have shapeEq := Database.table_of_findTable database name place shape lookup
    rw [present] at shapeEq
    cases shapeEq
    exact ⟨by simp, present⟩

/-- For every database, positions and name: if the name finds a table at a position that the drop
keeps, the database after {name}`Database.drop` finds the same table, with the same rows, at the
transported position ({name}`keptBelow`). In plain words, dropping other objects moves the table but
keeps what it holds. Proof sketch: {name}`Catalog.findTable_drop_kept` and {name}`Database.table_drop_kept`. -/
theorem Database.tableNamed_drop_kept {database : Database} {positions : List Nat} {name : Identifier}
    {position : Nat} {table : Table} (found : database.tableNamed name = some (position, table))
    (kept : !positions.contains position) :
    (database.drop positions).tableNamed name = some (keptBelow positions position, table) := by
  obtain ⟨lookup, present⟩ := Database.tableNamed_some found
  have moved := Catalog.findTable_drop_kept lookup kept
  have same := Database.table_drop_kept database positions kept
  rw [present] at same
  rw [Database.tableNamed_of_findTable moved, same]
  rfl

/-- For every database, name, position, table, name of a new table and its definition: if the name finds the
table at the position in the database, the database after CREATE TABLE ({name}`Database.createTable`) finds the
same table, with the same rows, at the same position. In plain words, creating a table does not disturb a table
found by name. The theorem requires nothing of the new name or definition, and it is not about a name that finds
no table. Proof sketch: {name}`Catalog.findTable_append_of_some` and {name}`Database.table_createTable`. -/
theorem Database.tableNamed_createTable {database : Database} {name : Identifier} {position : Nat}
    {table : Table} (found : database.tableNamed name = some (position, table))
    (created : Identifier) (definition : CatalogTable) :
    (database.createTable created definition).tableNamed name = some (position, table) := by
  obtain ⟨lookup, present⟩ := Database.tableNamed_some found
  have moved := Catalog.findTable_append_of_some [{ name := created, entry := .table definition }] lookup
  rw [Database.tableNamed_of_findTable (by exact moved), Database.table_createTable created definition present]
  rfl

/-- For every database, name, table found by the name and catalog in which the name finds the table's definition at
the same position: the database with that catalog finds the same table, with the same rows, at the same position.
In plain words, a rewrite of the catalog that leaves one table's name, position and definition as they are, such as
a rename of another table, does not disturb the table found by that name. Proof sketch: the new catalog finds the
definition at the position, so {name}`Database.table_of_findTable` gives the table with the rows of the position,
which are the rows of the old table. -/
theorem Database.tableNamed_rewrite {database : Database} {name : Identifier} {position : Nat} {table : Table}
    (found : database.tableNamed name = some (position, table)) {renamed : Catalog}
    (same : renamed.findTable name = some (position, table.shape)) :
    ({ database with catalog := renamed } : Database).tableNamed name = some (position, table) := by
  obtain ⟨-, present⟩ := Database.tableNamed_some found
  have moved := Database.table_of_findTable ({ database with catalog := renamed } : Database) name position table.shape same
  have old := Database.table_of_findTable database name position table.shape (Database.tableNamed_some found).1
  rw [present] at old
  rw [Database.tableNamed_of_findTable same, moved]
  change some (position, ({ shape := table.shape, rows := database.rows.getD position [] } : Table)) = _
  rw [← Option.some.inj old]

/-- For any profile, catalog and database, conformance requires the given catalog
and an admitted database. Proof sketch: unfold the definition. -/
theorem Conforms_iff (profile : Profile) (catalog : Catalog) (database : Database) :
    Conforms profile catalog database ↔ database.catalog = catalog ∧ database.Admitted profile := Iff.rfl

/-- For every catalog, name, table and position below the catalog length,
{name}`Catalog.createTable` keeps the entry at the position. -/
theorem Catalog.tableAt_createTable_below (catalog : Catalog) (name : Identifier) (table : CatalogTable)
    {position : Nat} (below : position < catalog.length) :
    (catalog.createTable name table).tableAt position = catalog.tableAt position := by
  simp [Catalog.tableAt, Catalog.createTable, List.getElem?_append_left below]

/-- For every catalog, name and table, after {name}`Catalog.createTable` the position
{lean}`catalog.length` holds the new table. -/
theorem Catalog.tableAt_createTable_end (catalog : Catalog) (name : Identifier) (table : CatalogTable) :
    (catalog.createTable name table).tableAt catalog.length = some table := by
  simp [Catalog.tableAt, Catalog.createTable]

/-- For every catalog, name, table and position above the catalog length, the position
holds no table after {name}`Catalog.createTable`. -/
theorem Catalog.tableAt_createTable_above (catalog : Catalog) (name : Identifier) (table : CatalogTable)
    {position : Nat} (above : catalog.length < position) :
    (catalog.createTable name table).tableAt position = none := by
  simp [Catalog.tableAt, Catalog.createTable, List.getElem?_eq_none (by simp; omega : (catalog ++ [_]).length ≤ position)]

/-- For every database, name and table definition: if the database has one row list for each catalog
object, then after CREATE TABLE ({name}`Database.createTable`) the position at the old catalog length holds a
table with the definition and no rows. In plain words, the new table is at the end and is empty. The theorem
says nothing about a database whose row lists and catalog differ in length. Proof sketch: the catalog entry at
the end is the new table ({name}`Catalog.tableAt_createTable_end`), and the row list at that position is the
appended empty list. -/
theorem Database.table_createTable_end {database : Database} (name : Identifier) (table : CatalogTable)
    (aligned : database.rows.length = database.catalog.length) :
    (database.createTable name table).table database.catalog.length = some { shape := table, rows := [] } := by
  have empty : (database.rows ++ [[]]).getD database.catalog.length [] = [] := by
    rw [← aligned]; simp
  simp only [Database.table, Database.createTable, Catalog.tableAt_createTable_end, Option.map_some, empty]

/-- Appending an empty table preserves aligned rows and admission of each table,
independently of catalog validity. Proof sketch: positions below the old length keep
their rows, the new position has no rows, and higher positions have no table. -/
private theorem appendEmptyTables {database : Database} (name : Identifier) (table : CatalogTable)
    (shaped : database.RowsShaped) (tables : database.EveryTable fun _ t => t.Admitted) :
    (database.createTable name table).RowsShaped ∧
    (database.createTable name table).EveryTable fun _ t => t.Admitted := by
  refine ⟨shaped.append { name, entry := .table table }, fun position => ?_⟩
  · intro result found
    unfold Database.createTable at found
    rcases Nat.lt_trichotomy position database.catalog.length with below | equal | above
    · have kept : ({ catalog := database.catalog.createTable name table, rows := database.rows ++ [[]] } : Database).table
          position = database.table position := by
        simp only [Database.table, Catalog.tableAt_createTable_below _ _ _ below, rows_getD_append_nil]
      rw [kept] at found
      exact tables position result found
    · subst equal
      simp only [Database.table, Catalog.tableAt_createTable_end, Option.map_some, Option.some.injEq,
        rows_getD_append_nil] at found
      subst found
      have empty : database.rows.getD database.catalog.length [] = [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by have := shaped.1; omega : database.rows.length ≤ database.catalog.length)]
      exact Table.Admitted.ofEmpty empty
    · simp [Database.table, Catalog.tableAt_createTable_above _ _ _ above] at found

/-- For every profile, catalog, database, name and table, assume:
* The database satisfies {name}`Conforms` with the catalog.
* The catalog from {name}`Catalog.createTable` satisfies {name}`Catalog.Valid`.
Then the database after CREATE TABLE (the new catalog, and an empty row list appended)
satisfies {name}`Conforms` with the new catalog. Proof sketch: positions below the old
length keep their entry and rows; the new position holds the table with no rows; positions
above it hold nothing. -/
theorem Conforms.createTable {catalog : Catalog} {database : Database} (name : Identifier) (table : CatalogTable)
    (conforms : Conforms profile catalog database)
    (catalogValid : (catalog.createTable name table).Valid profile.limits) :
    Conforms profile (catalog.createTable name table)
      { catalog := database.catalog.createTable name table, rows := database.rows ++ [[]] } := by
  obtain ⟨same, admitted⟩ := conforms
  subst same
  obtain ⟨shaped, tables⟩ := appendEmptyTables name table admitted.rowsShaped (fun _ _ found => admitted.table found)
  exact ⟨rfl, Database.Admitted.ofTables catalogValid shaped tables⟩

/-- For any conforming database and CREATE TABLE with a valid resulting catalog, the
database after the same operation conforms to that catalog. Proof sketch: append either
one or two empty tables, then use validity of the final catalog. -/
theorem Conforms.createTableWithSequence {catalog : Catalog} {database : Database} (name : Identifier) (table : CatalogTable)
    (conforms : Conforms profile catalog database)
    (catalogValid : (catalog.createTableWithSequence name table).Valid profile.limits) :
    Conforms profile (catalog.createTableWithSequence name table) (database.createTableWithSequence name table) := by
  obtain ⟨same, admitted⟩ := conforms
  subst same
  obtain ⟨shaped, tables⟩ := appendEmptyTables name table admitted.rowsShaped (fun _ _ found => admitted.table found)
  simp only [Catalog.createTableWithSequence, Database.createTableWithSequence, Database.createTable] at catalogValid ⊢
  by_cases needs : (database.catalog.createTable name table).needsSequence table
  · simp [needs, -List.append_assoc] at catalogValid ⊢
    obtain ⟨aligned, all⟩ := appendEmptyTables Catalog.sequenceName Catalog.sequenceTable shaped tables
    exact ⟨rfl, Database.Admitted.ofTables catalogValid aligned all⟩
  · simp [needs, -List.append_assoc] at catalogValid ⊢
    exact ⟨rfl, Database.Admitted.ofTables catalogValid shaped tables⟩

end Belay.Sqlite.Model
