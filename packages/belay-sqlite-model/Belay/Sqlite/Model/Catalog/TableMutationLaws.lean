module

public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
import Belay.Sqlite.Model.Catalog.DropKeyLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.DatabaseData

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

/-- For every database, name and table, CREATE TABLE appends the user table first.
If the resulting catalog needs a sequence table, SQLite appends it too.
Proof sketch: unfold database creation. -/
theorem Database.createTableWithSequence_eq (database : Database) (name : Identifier) (table : CatalogTable) :
    database.createTableWithSequence name table =
      let created := database.createTable name table
      if created.catalog.needsSequence table then created.createTable Catalog.sequenceName Catalog.sequenceTable
      else created := by rfl

/-- For every catalog, name and table, CREATE TABLE appends the user table first.
If that catalog needs a sequence table, SQLite appends it too.
Proof sketch: unfold catalog creation. -/
theorem Catalog.createTableWithSequence_eq (catalog : Catalog) (name : Identifier) (table : CatalogTable) :
    catalog.createTableWithSequence name table =
      let created := catalog.createTable name table
      if created.needsSequence table then created.createTable Catalog.sequenceName Catalog.sequenceTable
      else created := by rfl

/-- For any database, name and table, the catalog after CREATE TABLE is the result
of the catalog operation. Proof sketch: both use the same test for a new sequence table. -/
theorem Database.catalog_createTableWithSequence (database : Database) (name : Identifier) (table : CatalogTable) :
    (database.createTableWithSequence name table).catalog = database.catalog.createTableWithSequence name table := by
  simp only [Database.createTableWithSequence, Catalog.createTableWithSequence, Database.createTable]
  by_cases needs : (database.catalog.createTable name table).needsSequence table <;> simp [needs]

/-- Creating a view appends its named entry. Proof sketch: unfold the catalog operation. -/
theorem Catalog.createView_eq (catalog : Catalog) (name : Identifier) (view : CatalogView) :
    catalog.createView name view = catalog ++ [{ name, entry := .view view }] := by rfl

/-- Creating a new index appends its named entry. Proof sketch: unfold the catalog operation. -/
theorem Catalog.createIndex_eq (catalog : Catalog) (name : Identifier) (index : CatalogIndex) :
    catalog.createIndex name index = catalog ++ [{ name, entry := .index index }] := by rfl

/-! Preserving a catalog-dependent property of every table when replacing one list of rows. -/


/-- For the given fact of a table and database: every table of the database has the fact, with
the catalog of the database. -/
abbrev Database.Every (fact : Catalog → Nat → Table → Prop) (database : Database) : Prop :=
  database.EveryTable fun position table => fact database.catalog position table

/-- For every fact, database, position, table and rows: if every table of the database has the
fact, the database has the table at the position, and the table with the rows has the fact over
the catalog, then every table of the database after {name}`Database.setRows` with the rows at
the position has it. Proof sketch: the catalog does not change; at the position the table has the
new rows ({name}`Database.table_setRows`), or, for a position past the end of the row lists, the
database does not change; at every other position the table is the same
({name}`Database.table_setRows_other`). -/
theorem Database.Every.setRows {fact : Catalog → Nat → Table → Prop} {database : Database}
    (every : database.Every fact) {target : Nat} {table : Table} (found : database.table target = some table)
    {rows : List Row} (stored : fact database.catalog target { table with rows }) :
    (database.setRows target rows).Every fact := by
  intro position other present
  by_cases same : position = target
  · subst same
    by_cases aligned : position < database.rows.length
    · rw [Database.table_setRows rows found aligned, Option.some.injEq] at present
      subst present
      exact stored
    · have unchanged : database.setRows position rows = database := by
        simp only [Database.setRows, List.set_eq_of_length_le (Nat.le_of_not_lt aligned)]
      rw [unchanged] at present ⊢
      exact every position other present
  · rw [Database.table_setRows_other database rows same] at present
    exact every position other present

/-- For every database and position: if the database has a table at the position, its rows are the
rows of the database there. Proof sketch: the definition of {name}`Database.table`. -/
theorem Database.table_rows_eq {database : Database} {position : Nat} {table : Table}
    (found : database.table position = some table) : table.rows = database.rows.getD position [] := by
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp found
  rw [← same]

/-- For every fact, database, position and change of rows: if every table of the database has the fact,
and the table at the position (when there is one) with the changed rows has the fact for the position,
then every table of the database after {name}`Database.setRows` with the changed rows has it. A position
without a table requires nothing. Proof sketch: {name}`Database.Every.setRows` at the table; without a
table, every table of the database is the same ({name}`Database.table_setRows_other`). -/
theorem Database.Every.change {fact : Catalog → Nat → Table → Prop} {database : Database}
    (every : database.Every fact) {position : Nat} {change : List Row → List Row}
    (stored : ∀ table, database.table position = some table →
      fact database.catalog position { table with rows := change (database.rows.getD position []) }) :
    (database.setRows position (change (database.rows.getD position []))).Every fact := by
  cases found : database.table position with
  | some table => exact every.setRows found (stored table found)
  | none =>
    intro other table present
    by_cases same : other = position
    · subst same
      simp [Database.table, Database.setRows] at found present
      simp_all
    · rw [Database.table_setRows_other _ _ same] at present
      exact every other table present

/-- For every fact and database, the fact holds throughout the database exactly
when each table lookup supplies a table with that fact for this catalog and position.
Proof sketch: unfold the two table quantifiers. -/
theorem Database.Every_iff (database : Database) (fact : Catalog → Nat → Table → Prop) :
    database.Every fact ↔ ∀ position table, database.table position = some table →
      fact database.catalog position table := Iff.rfl

/-- For every database, position and row list, replacing the stored rows updates
that position alone, with no change beyond the end. Proof sketch: unfold the update. -/
theorem Database.setRows_eq (database : Database) (position : Nat) (rows : List Row) :
    database.setRows position rows = { database with rows := database.rows.set position rows } := by rfl

/-- For the given property of a table and database: the property holds for every table of the
database. For {name}`Table.NotNull` this is {name}`Database.NotNull`, and other table properties use the same quantification. -/
abbrev Database.EachTable (database : Database) (atom : Table → Prop) : Prop :=
  database.EveryTable fun _ table => atom table

/-- For every atom, database, position, table and rows: if every table of the database has the
atom, the database has the table at the position, and the table with the rows has the atom, then
every table of the database after {name}`Database.setRows` with the rows at the position has it.
Proof sketch: {name}`Database.Every.setRows` with a fact that ignores catalog and position.
Its out-of-range case needs no assumption about the number of row lists. -/
theorem Database.EachTable.setRows {atom : Table → Prop} {database : Database} (every : database.EachTable atom)
    {target : Nat} {table : Table} (found : database.table target = some table) {rows : List Row}
    (stored : atom { table with rows }) : (database.setRows target rows).EachTable atom :=
  Database.Every.setRows (fact := fun _ _ table => atom table) every found stored

/-- For every atom, database and positions: if every table of the database has the atom, every
table of the database after {name}`Database.drop` has it. Proof sketch: a table after the drop is
a table of the database ({name}`Database.table_drop_cases`). -/
theorem Database.EachTable.drop {atom : Table → Prop} {database : Database} (every : database.EachTable atom)
    (positions : List Nat) : (database.drop positions).EachTable atom := by
  intro position table present
  obtain ⟨old, _, _, found⟩ := Database.table_drop_cases present
  exact every old table found

/-! The frame lemmas of the five table atoms of {lit}`Database.Admitted` (ADR 0022, D3, slice 4):
"rowids distinct", "rowids in range", "rows wide", "rows stored" and "rows aliased". Each atom
says a fact of the rows of one table with its catalog entry, so a table whose rows are rows of a
table that satisfies the atom, with the same part of the entry, satisfies it. "Rowids distinct" also
needs the rows to be a sublist, because a repeated row would repeat its rowid. -/


/-- The frame lemma of {name}`Table.RowidsDistinct`, for every two tables: if the first satisfies
it and the rows of the second are a sublist of the rows of the first, the second satisfies it. The
entries can differ. Proof sketch: the rowids of a sublist are a sublist of the rowids, and a
sublist of a list without repeats has none ({name}`List.Nodup.sublist`). -/
theorem Table.RowidsDistinct.frame {table other : Table} (distinct : table.RowidsDistinct)
    (sublist : other.rows.Sublist table.rows) : other.RowidsDistinct :=
  distinct.sublist (sublist.map Row.rowid)

/-- The frame lemma of {name}`Table.RowidsInRange`, for every two tables: if the first satisfies
it and each row of the second is a row of the first, the second satisfies it. The entries can
differ. Proof sketch: the rowid of a row of the second is the rowid of the same row of the first. -/
theorem Table.RowidsInRange.frame {table other : Table} (inRange : table.RowidsInRange)
    (rows : ∀ row ∈ other.rows, row ∈ table.rows) : other.RowidsInRange :=
  fun row member => inRange row (rows row member)

/-- The frame lemma of {name}`Table.RowsWide`, for every two tables: if the first satisfies it, each
row of the second is a row of the first, and the second has as many columns as the first, the second
satisfies it. Proof sketch: a row of the second is a row of the first, whose width is the width of
the first, which is the width of the second. -/
theorem Table.RowsWide.frame {table other : Table} (wide : table.RowsWide)
    (rows : ∀ row ∈ other.rows, row ∈ table.rows) (columns : other.shape.columns.length = table.shape.columns.length) :
    other.RowsWide :=
  fun row member => (wide row (rows row member)).trans columns.symm

/-- The frame lemma of {name}`Table.RowsStored`, for every two tables: if the first satisfies it,
each row of the second is a row of the first, and the second has the same columns, the second
satisfies it. Proof sketch: a row of the second is a row of the first, which is stored for the same
columns. -/
theorem Table.RowsStored.frame {table other : Table} (stored : table.RowsStored)
    (rows : ∀ row ∈ other.rows, row ∈ table.rows) (columns : other.shape.columns = table.shape.columns) :
    other.RowsStored :=
  fun row member => columns ▸ stored row (rows row member)

/-- The frame lemma of {name}`Table.RowsAliased`, for every two tables: if the first satisfies it,
each row of the second is a row of the first, and the second has the same rowid alias, the second
satisfies it. Proof sketch: a row of the second is a row of the first, which is aliased for the
same alias. -/
theorem Table.RowsAliased.frame {table other : Table} (aliased : table.RowsAliased)
    (rows : ∀ row ∈ other.rows, row ∈ table.rows) (alias : other.shape.rowidAlias = table.shape.rowidAlias) :
    other.RowsAliased :=
  fun row member => alias ▸ aliased row (rows row member)

/-! NOT NULL and strict typing depend on a row and the columns of its table. -/


/-- The frame lemma of {name}`Table.NotNull`, for every two tables: if the first satisfies it,
each row of the second is a row of the first, and the second has the same columns, the second
satisfies it. The CHECK constraints and the keys of the entries can differ. Proof sketch: a cell
of a row of the second at a NOT NULL column is the cell of the same row of the first. -/
theorem Table.NotNull.frame {table other : Table} (notNull : table.NotNull)
    (rows : ∀ row ∈ other.rows, row ∈ table.rows) (columns : other.shape.columns = table.shape.columns) :
    other.NotNull :=
  fun row member position column value atColumn atValue flagged =>
    notNull row (rows row member) position column value (columns ▸ atColumn) atValue flagged

/-- The frame lemma of {name}`Table.TypesFit`, for every two tables: if the first satisfies it,
each row of the second is a row of the first, and the second has the same columns, the second
satisfies it. Proof sketch: a cell of a row of the second at a column is the cell of the same row
of the first at the same column. -/
theorem Table.TypesFit.frame {table other : Table} (fits : table.TypesFit)
    (rows : ∀ row ∈ other.rows, row ∈ table.rows) (columns : other.shape.columns = table.shape.columns) :
    other.TypesFit :=
  fun row member position column value atColumn atValue =>
    fits row (rows row member) position column value (columns ▸ atColumn) atValue

/-! Writes that store rows: {name}`Belay.Sqlite.Model.Database.setRows` keeps conformance when
the new rows are valid, and writes to distinct positions commute. -/


/-- For every conforming database, position, table in its view and rows: if the table with
the rows satisfies {name}`Table.Admitted`, then storing the rows at the position
({name}`Database.setRows`) conforms to the same catalog. Use this for one-table writes.
The proof separates the changed position from the others. -/
theorem Conforms.setRows {database : Database} {position : Nat} {table : Table} {rows : List Row}
    (conforms : Conforms profile catalog database) (present : database.table position = some table)
    (valid : ({ table with rows } : Table).Admitted) : Conforms profile catalog (database.setRows position rows) := by
  obtain ⟨same, admitted⟩ := conforms
  subst same
  have length := admitted.rowsShaped.1
  have found := Database.tableAt_of_table present
  have below : position < database.rows.length := by
    rw [Catalog.tableAt_eq] at found
    cases h : database.catalog[position]? with
    | none => simp [h] at found
    | some _ => exact length ▸ (List.getElem?_eq_some_iff.mp h).1
  refine ⟨rfl, Database.Admitted.ofTables admitted.catalogSupported
    ⟨by simp [Database.setRows, length], fun other => ?_⟩ fun other => ?_⟩
  · intro absent
    change database.catalog.tableAt other = none at absent
    by_cases equal : other = position
    · subst other
      simp [absent] at found
    · simpa [Database.setRows, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm equal)] using
        admitted.rowsShaped.2 other absent
  · intro result found
    by_cases equal : other = position
    · subst other
      rw [Database.table_setRows rows present below] at found
      cases found
      exact valid
    · rw [Database.table_setRows_other database rows equal] at found
      exact admitted.table found

/-- For every database, two distinct positions and two row lists, storing the rows in
either order gives the same database. Use this equality for independent writes. Proof
sketch: only the row lists differ, and {lit}`List.set` at distinct positions commutes. -/
theorem Database.setRows_comm (database : Database) (first second : Nat)
    (firstRows secondRows : List Row) (different : first ≠ second) :
    (database.setRows first firstRows).setRows second secondRows =
      (database.setRows second secondRows).setRows first firstRows := by
  simp only [Database.setRows, Database.mk.injEq, true_and]
  exact List.set_comm _ _ different

/-- For every database and position: if the row list at the position is empty, storing an empty row list
there gives the database. Proof sketch: a position past the row lists is unchanged
({name}`List.set_eq_of_length_le`); otherwise the list at the position is already empty. -/
theorem Database.setRows_nil_of_getD {database : Database} {position : Nat}
    (empty : database.rows.getD position [] = []) : database.setRows position [] = database := by
  unfold Database.setRows
  congr 1
  rcases Nat.lt_or_ge position database.rows.length with below | above
  · have atPosition : database.rows[position] = [] := by simpa [List.getD_eq_getElem?_getD, below] using empty
    rw [← atPosition]
    exact List.set_getElem_self below
  · exact List.set_eq_of_length_le above

end Belay.Sqlite.Model
