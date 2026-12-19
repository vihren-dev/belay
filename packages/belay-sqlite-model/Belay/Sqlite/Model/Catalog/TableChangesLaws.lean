module

public import Belay.Sqlite.Model.Catalog.Database
public import Belay.Sqlite.Model.Catalog.ParentKeys
public import Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.Database
import all Belay.Sqlite.Model.Catalog.ParentKeys
import all Belay.Sqlite.Model.Catalog.Catalog

public section

set_option doc.verso true

/-! How the database operations change the table view {name}`Belay.Sqlite.Model.Database.table`.
Proofs about execution use these lemmas instead of unfolding the catalog and row lists. -/

namespace Belay.Sqlite.Model
/-- For every row list and index, appending one empty row list does not change the rows
that {lit}`getD` gives with the empty default. Proof sketch: induction on the rows; past
the end both sides give the default. -/
theorem rows_getD_append_nil : ∀ (rows : List (List Row)) (index : Nat),
    (rows ++ [[]]).getD index [] = rows.getD index []
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, index + 1 => rows_getD_append_nil rest index

/-- For every catalog and position that holds a table, {name}`Catalog.createTable` keeps
the table at that position. Proof sketch: the position is below the catalog length, so the
appended object does not change the element there. -/
theorem Catalog.tableAt_createTable {catalog : Catalog} {position : Nat} {shape : CatalogTable}
    (name : Identifier) (table : CatalogTable) (present : catalog.tableAt position = some shape) :
    (catalog.createTable name table).tableAt position = some shape := by
  have below : position < catalog.length := by
    unfold Catalog.tableAt at present
    cases h : catalog[position]? with
    | none => simp [h] at present
    | some _ => exact (List.getElem?_eq_some_iff.mp h).1
  unfold Catalog.tableAt at present ⊢
  simpa [Catalog.createTable, List.getElem?_append_left below] using present

/-- For every database, name, table and position with a table in the view, the database
after CREATE TABLE ({name}`Database.createTable`) has the same table at that position. Proof sketch: the catalog entry is kept
({name}`Catalog.tableAt_createTable`) and the appended empty row list does not change
{lit}`getD` ({name}`rows_getD_append_nil`). -/
theorem Database.table_createTable {database : Database} {position : Nat} {table : Table}
    (name : Identifier) (shape : CatalogTable) (present : database.table position = some table) :
    (database.createTable name shape).table position = some table := by
  unfold Database.table at present
  unfold Database.table Database.createTable
  cases h : database.catalog.tableAt position with
  | none => simp [h] at present
  | some old =>
    simp only [h, Option.map_some, Option.some.injEq] at present
    subst present
    simp only [Catalog.tableAt_createTable name shape h, Option.map_some, rows_getD_append_nil]

/-- For every catalog, position that holds a table and object, the catalog with the object
appended holds the same table at the position, as after CREATE INDEX
({name}`Catalog.createIndex`) and CREATE TRIGGER ({name}`Catalog.createTrigger`). Proof sketch:
the object is appended after every existing position. -/
theorem Catalog.tableAt_append {catalog : Catalog} {position : Nat} {shape : CatalogTable}
    (object : CatalogObject) (present : catalog.tableAt position = some shape) :
    (catalog ++ [object]).tableAt position = some shape := by
  have below : position < catalog.length := by
    unfold Catalog.tableAt at present
    cases h : catalog[position]? with
    | none => simp [h] at present
    | some _ => exact (List.getElem?_eq_some_iff.mp h).1
  unfold Catalog.tableAt at present ⊢
  simpa [List.getElem?_append_left below] using present

/-- For every database, object and position with a table in the view, the database with the
object appended to the catalog and an empty row list appended has the same table at that
position. Proof sketch: as {name}`Database.table_createTable`, with
{name}`Catalog.tableAt_append`. -/
theorem Database.table_append {database : Database} {position : Nat} {table : Table}
    (object : CatalogObject) (present : database.table position = some table) :
    ({ catalog := database.catalog ++ [object], rows := database.rows ++ [[]] } : Database).table
      position = some table := by
  unfold Database.table at present ⊢
  cases h : database.catalog.tableAt position with
  | none => simp [h] at present
  | some old =>
    simp only [h, Option.map_some, Option.some.injEq] at present
    subst present
    simp only [Catalog.tableAt_append object h, Option.map_some, rows_getD_append_nil]

/-- For every catalog, position that holds a table and column, after
{name}`Catalog.addColumn` the position holds the table with the column appended. Proof
sketch: the position holds a table entry, which {name}`Catalog.addColumn` replaces with
the extended entry by {lit}`List.set`. -/
theorem Catalog.tableAt_addColumn_same {catalog : Catalog} {position : Nat} {shape : CatalogTable}
    (column : CatalogColumn) (present : catalog.tableAt position = some shape) :
    (catalog.addColumn position column).tableAt position = some { shape with columns := shape.columns ++ [column] } := by
  unfold Catalog.tableAt at present
  unfold Catalog.addColumn
  split at present
  · rename_i name found
    have below : position < catalog.length := (List.getElem?_eq_some_iff.mp found).1
    simp only [found, Option.some.injEq] at present ⊢
    subst present
    simp [Catalog.tableAt, List.getElem?_set_self below]
  all_goals simp at present

/-- For every catalog, two distinct positions and column, {name}`Catalog.addColumn` at one
position leaves the entry at the other position unchanged. Proof sketch: {lit}`List.set`
at one position keeps every other element. -/
theorem Catalog.tableAt_addColumn_other (catalog : Catalog) {position other : Nat} (column : CatalogColumn)
    (distinct : other ≠ position) : (catalog.addColumn position column).tableAt other = catalog.tableAt other := by
  unfold Catalog.addColumn
  split
  · simp [Catalog.tableAt, List.getElem?_set_ne (Ne.symm distinct)]
  all_goals rfl

/-- For every database, position below the length of its row lists, table and rows: if the
view has the table at the position, then after {name}`Database.setRows` it has the table
with the rows. Proof sketch: the catalog is unchanged and {lit}`List.set` stores the rows
at a position below the length. -/
theorem Database.table_setRows {database : Database} {position : Nat} {table : Table} (rows : List Row)
    (present : database.table position = some table) (aligned : position < database.rows.length) :
    (database.setRows position rows).table position = some { table with rows } := by
  unfold Database.table at present ⊢
  cases h : database.catalog.tableAt position with
  | none => simp [h] at present
  | some old =>
    simp only [h, Option.map_some, Option.some.injEq] at present
    subst present
    simp [Database.setRows, h, List.getD_eq_getElem?_getD, List.getElem?_set_self aligned]

/-- For every database, two distinct positions and rows, {name}`Database.setRows` at one
position leaves the view at the other position unchanged. Proof sketch: the catalog is
unchanged and {lit}`List.set` keeps every other position. -/
theorem Database.table_setRows_other (database : Database) {position other : Nat} (rows : List Row)
    (distinct : other ≠ position) : (database.setRows position rows).table other = database.table other := by
  simp [Database.table, Database.setRows, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm distinct)]
/-- For every database whose row lists match its catalog, object and position: the table at the
position after the object and an empty row list are appended is the table at the position
before, or a table without rows. Proof sketch: a position below the old catalog length sees the
old catalog entry and row list; every other position reads the appended empty row list or the
default. -/
theorem Database.table_append_cases {database : Database} (aligned : database.rows.length = database.catalog.length)
    (object : CatalogObject) {position : Nat} {table : Table}
    (present : ({ catalog := database.catalog ++ [object], rows := database.rows ++ [[]] } : Database).table position =
      some table) :
    database.table position = some table ∨ table.rows = [] := by
  by_cases below : position < database.catalog.length
  · refine .inl ?_
    unfold Database.table Catalog.tableAt at present ⊢
    rw [List.getElem?_append_left below, rows_getD_append_nil] at present
    exact present
  · refine .inr ?_
    unfold Database.table at present
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp present
    rw [← same]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    split
    · omega
    · rename_i _ beyond
      cases rest : position - database.rows.length with
      | zero => simp
      | succ _ => simp

/-- For any catalog and column, adding the column at a position without a table
cannot create a table there. Proof sketch: only an existing table can change. -/
theorem Catalog.tableAt_addColumn_none {catalog : Catalog} {position : Nat}
    (column : CatalogColumn) (absent : catalog.tableAt position = none) :
    (catalog.addColumn position column).tableAt position = none := by
  unfold Catalog.addColumn
  split
  · rename_i name shape entry
    simp [Catalog.tableAt, entry] at absent
  all_goals exact absent

/-- Creating a table appends exactly one empty row list alongside the catalog entry.
Proof sketch: Expand table creation into the catalog and row storage updates. -/
theorem Database.createTable_eq (database : Database) (name : Identifier) (table : CatalogTable) :
    database.createTable name table =
      { catalog := database.catalog.createTable name table, rows := database.rows ++ [[]] } := by rfl

/-- Creating a table appends its named entry. Proof sketch: unfold the catalog operation. -/
theorem Catalog.createTable_eq (catalog : Catalog) (name : Identifier) (table : CatalogTable) :
    catalog.createTable name table = catalog ++ [{ name, entry := .table table }] := by rfl

/-- Creating a view appends its named entry. Proof sketch: unfold the catalog operation. -/
theorem Catalog.createView_eq (catalog : Catalog) (name : Identifier) (view : CatalogView) :
    catalog.createView name view = catalog ++ [{ name, entry := .view view }] := by rfl

/-- Creating a new index appends its named entry. Proof sketch: unfold the catalog operation. -/
theorem Catalog.createIndex_eq (catalog : Catalog) (name : Identifier) (index : CatalogIndex) :
    catalog.createIndex name index = catalog ++ [{ name, entry := .index index }] := by rfl

end Belay.Sqlite.Model
