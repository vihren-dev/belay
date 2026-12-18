module

public import Belay.Sqlite.Model.Catalog.ParentKeys
public import Belay.Sqlite.Model.Catalog.Catalog
public import Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.DatabaseFacts

public import Belay.Sqlite.Model.Catalog.RowConstraints
public import Belay.Sqlite.Model.Catalog.StrictTypeChecks
import all Belay.Sqlite.Model.Catalog.RowConstraints

public section

set_option doc.verso true

/-! Proofs about admission of tables and databases for clients reasoning about schema changes. -/

namespace Belay.Sqlite.Model

/-- Each row of a table satisfying {name}`Table.RowsWide` has as many values as the
table has columns. Proof sketch: specialize the width condition to the given member. -/
theorem Table.RowsWide.length_eq {table : Table} (wide : table.RowsWide)
    {row : Row} (member : row ∈ table.rows) :
    row.values.length = table.shape.columns.length := wide row member

/-- For every table without rows, the table satisfies {name}`Table.Admitted`: each of its facts
is about rows. Proof sketch: each field quantifies over the rows, and with no rows
{lit}`simp` closes it. -/
theorem Table.Admitted.ofEmpty {table : Table} (empty : table.rows = []) : table.Admitted := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Table.RowidsDistinct, Table.RowidsInRange, Table.RowsWide, Table.RowsStored, Table.RowsAliased, empty]

/-- For every admitted database and every table at a position of it, the table satisfies
{name}`Table.Admitted`. Proof sketch: each database field holds at every table, so it gives
the table field at the table's position. -/
theorem Database.Admitted.table {database : Database} {position : Nat} {table : Table}
    (admitted : database.Admitted profile)
    (present : database.table position = some table) : table.Admitted :=
  ⟨admitted.rowidsDistinct position table present, admitted.rowidsInRange position table present,
    admitted.rowsWide position table present, admitted.rowsStored position table present,
    admitted.rowsAliased position table present⟩

/-- For every database: if its catalog satisfies {name}`Catalog.Valid` under the profile's
limits, it satisfies {name}`Database.RowsShaped`, and every table satisfies
{name}`Table.Admitted`, then the database satisfies {name}`Database.Admitted`. Proof sketch:
the catalog and row-shape fields are the premises, and each other field takes the same field of
{name}`Table.Admitted` at each table. -/
theorem Database.Admitted.ofTables {database : Database} (catalogSupported : database.catalog.Valid profile.limits)
    (rowsShaped : database.RowsShaped) (tables : database.EveryTable fun _ table => table.Admitted) :
    database.Admitted profile :=
  ⟨catalogSupported, rowsShaped, fun position table present => (tables position table present).rowidsDistinct,
    fun position table present => (tables position table present).rowidsInRange,
    fun position table present => (tables position table present).rowsWide,
    fun position table present => (tables position table present).rowsStored,
    fun position table present => (tables position table present).rowsAliased⟩

/-- For every rowid, validity means that it fits in a signed 64-bit integer. Proof sketch: unfold {name}`validRowid`. -/
theorem validRowid_iff (rowid : Int) :
    validRowid rowid ↔ -(2 ^ 63 : Int) ≤ rowid ∧ rowid < 2 ^ 63 := Iff.rfl

/-- For every row and column list, storage requires each corresponding cell to
be fixed by its column affinity. Proof sketch: unfold {name}`Row.Stored`. -/
theorem Row.Stored_iff (columns : List CatalogColumn) (row : Row) :
    row.Stored columns ↔ ∀ (position : Nat) (column : CatalogColumn) (value : Value),
        columns[position]? = some column → row.values[position]? = some value →
        Value.store column.affinity value = value := Iff.rfl

/-- For every row and optional alias, the alias cell must contain the rowid
whenever an alias exists. Proof sketch: unfold {name}`Row.Aliased`. -/
theorem Row.Aliased_iff (alias : Option Nat) (row : Row) :
    row.Aliased alias ↔ ∀ position, alias = some position → row.values[position]? = some (.integer row.rowid) := Iff.rfl

/-- Every table has distinct rowids exactly when its rowid list has no duplicate.
Proof sketch: unfold {name}`Table.RowidsDistinct`. -/
theorem Table.rowidsDistinct_iff_nodup (table : Table) :
    table.RowidsDistinct ↔ (table.rows.map Row.rowid).Nodup := Iff.rfl

/-- A table has rowids in range exactly when every stored row has a valid rowid.
Proof sketch: unfold {name}`Table.RowidsInRange`. -/
theorem Table.rowidsInRange_iff_forall (table : Table) :
    table.RowidsInRange ↔ ∀ row ∈ table.rows, validRowid row.rowid := Iff.rfl

/-- A table has the required width exactly when each row has one cell per column.
Proof sketch: unfold {name}`Table.RowsWide`. -/
theorem Table.rowsWide_iff_forall (table : Table) :
    table.RowsWide ↔ ∀ row ∈ table.rows, row.values.length = table.shape.columns.length := Iff.rfl

/-- For every table, {name}`Table.RowsStored` holds exactly when
every row is stored with the column affinities. Proof sketch: unfold the predicate. -/
theorem Table.RowsStored_iff_forall (table : Table) :
    table.RowsStored ↔ ∀ row ∈ table.rows, row.Stored table.shape.columns := Iff.rfl

/-- For every table, {name}`Table.RowsAliased` holds exactly when
every row agrees with the rowid alias. Proof sketch: unfold the predicate. -/
theorem Table.RowsAliased_iff_forall (table : Table) :
    table.RowsAliased ↔ ∀ row ∈ table.rows, row.Aliased table.shape.rowidAlias := Iff.rfl

/-- For every table, {name}`Table.NotNull` holds exactly when
each cell in a NOT NULL column differs from NULL. Proof sketch: unfold the predicate. -/
theorem Table.NotNull_iff_forall (table : Table) :
    table.NotNull ↔ ∀ row ∈ table.rows, ∀ (position : Nat) (column : CatalogColumn) (value : Value),
    table.shape.columns[position]? = some column → row.values[position]? = some value →
    column.notNull = true → value ≠ .null := Iff.rfl

/-- For every table, {name}`Table.TypesFit` holds exactly when
each cell fits the declared strict type when present. Proof sketch: unfold the predicate. -/
theorem Table.TypesFit_iff_forall (table : Table) :
    table.TypesFit ↔ ∀ row ∈ table.rows, ∀ (position : Nat) (column : CatalogColumn) (value : Value),
    table.shape.columns[position]? = some column → row.values[position]? = some value →
    column.strictType.all (·.fits value) = true := Iff.rfl

/-- For every database, a property holds for every table exactly when it holds
at every successful table lookup.
Proof sketch: unfold {name}`Database.EveryTable`. -/
theorem Database.EveryTable_iff (database : Database) (property : Nat → Table → Prop) :
    database.EveryTable property ↔ ∀ position table, database.table position = some table → property position table := Iff.rfl

/-- For every database, the row lists match the catalog in length and are empty
at positions without tables.
Proof sketch: unfold {name}`Database.RowsShaped`. -/
theorem Database.RowsShaped_iff (database : Database) :
    database.RowsShaped ↔ database.rows.length = database.catalog.length ∧
    ∀ position, database.catalog.tableAt position = none → database.rows.getD position [] = [] := Iff.rfl

/-- For every database, the rowids are distinct in each table.
Proof sketch: unfold {name}`Database.RowidsDistinct`. -/
theorem Database.RowidsDistinct_iff (database : Database) :
    database.RowidsDistinct ↔ database.EveryTable fun _ table => table.RowidsDistinct := Iff.rfl

/-- For every database, the rowids are in range in each table.
Proof sketch: unfold {name}`Database.RowidsInRange`. -/
theorem Database.RowidsInRange_iff (database : Database) :
    database.RowidsInRange ↔ database.EveryTable fun _ table => table.RowidsInRange := Iff.rfl

/-- For every database, each row has the width of its table.
Proof sketch: unfold {name}`Database.RowsWide`. -/
theorem Database.RowsWide_iff (database : Database) :
    database.RowsWide ↔ database.EveryTable fun _ table => table.RowsWide := Iff.rfl

/-- For every database, each row has the stored form for its columns.
Proof sketch: unfold {name}`Database.RowsStored`. -/
theorem Database.RowsStored_iff (database : Database) :
    database.RowsStored ↔ database.EveryTable fun _ table => table.RowsStored := Iff.rfl

/-- For every database, each row agrees with the rowid alias of its table.
Proof sketch: unfold {name}`Database.RowsAliased`. -/
theorem Database.RowsAliased_iff (database : Database) :
    database.RowsAliased ↔ database.EveryTable fun _ table => table.RowsAliased := Iff.rfl

/-- For every database, the NOT NULL constraints hold exactly when they hold in each table.
Proof sketch: unfold {name}`Database.NotNull`. -/
theorem Database.NotNull_iff (database : Database) :
    database.NotNull ↔ database.EveryTable fun _ table => table.NotNull := Iff.rfl

/-- For every database, the strict types fit exactly when they hold in each table.
Proof sketch: unfold {name}`Database.TypesFit`. -/
theorem Database.TypesFit_iff (database : Database) :
    database.TypesFit ↔ database.EveryTable fun _ table => table.TypesFit := Iff.rfl

end Belay.Sqlite.Model
