module

public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.DatabaseData
import all Init.Data.String.Modify

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every declared type that aliases the rowid ({name}`aliasesRowid`), the affinity of the type
({name}`affinityOf`) is INTEGER. Proof sketch: the type in capitals is INTEGER, which contains INT. -/
theorem affinityOf_of_aliasesRowid {declared : Option String} (aliases : aliasesRowid declared = true) :
    affinityOf declared = .integer := by
  cases declared with
  | none => simp [aliasesRowid] at aliases
  | some text =>
    simp only [aliasesRowid, Option.map_some, beq_iff_eq, Option.some.injEq] at aliases
    have upper : String.ofList (text.toList.map Char.toUpper) = text.toUpper := by
      simp [String.toUpper, String.map_eq_internal]
    simp only [affinityOf, upper, aliases]
    decide

/-- For every declared type that {name}`StrictType.ofReported` reads as ANY, the type is the text
{lit}`ANY`. Proof sketch: only the case for {lit}`ANY` gives that strict type. -/
theorem eq_any_of_ofReported {declared : Option String} (any : StrictType.ofReported declared = some .any) :
    declared = some "ANY" := by
  unfold StrictType.ofReported at any
  split at any <;> simp_all

/-- The ANY type cannot alias the rowid because its uppercase spelling differs from INTEGER. -/
theorem aliasesRowid_any : aliasesRowid (some "ANY") = false := by
  have upper : "ANY".toUpper ≠ "INTEGER" := by
    rw [String.toUpper, String.map_eq_internal]
    decide
  simp [aliasesRowid, upper]

/-- The canonical INTEGER spelling qualifies for rowid aliasing.
Proof sketch: Compute the uppercase spelling, then evaluate the alias test. -/
theorem aliasesRowid_integer : aliasesRowid (some "INTEGER") = true := by
  have upper : "INTEGER".toUpper = "INTEGER" := by
    rw [String.toUpper, String.map_eq_internal]
    decide
  simp [aliasesRowid, upper]

/-- Every strict column type accepts NULL. The NOT NULL constraint is checked separately.
Proof sketch: Split on the strict type. Every branch accepts NULL. -/
theorem StrictType.fits_null (kind : StrictType) : kind.fits .null = true := by
  cases kind <;> rfl

/-- For a stored row and an existing column, reading the cell with NULL as the fallback
gives a {name}`Value.Stored` value for that affinity. A missing cell reads NULL.
Proof sketch: split on whether the cell exists and apply storedness when it does. -/
theorem Row.Stored.getD {row : Row} {columns : List CatalogColumn} (stored : row.Stored columns)
    {position : Nat} {column : CatalogColumn} (found : columns[position]? = some column) :
    Value.Stored column.affinity (row.values.getD position .null) := by
  rw [List.getD_eq_getElem?_getD]
  cases cell : row.values[position]? with
  | none => exact Or.inl (Value.store_null _)
  | some value => exact stored position column value found cell

/-- In any table with distinct rowids, two member rows with equal rowids are equal.
Proof sketch: their indices in the rowid list coincide because that list has no duplicates. -/
theorem Table.RowidsDistinct.row_eq {table : Table} (distinct : table.RowidsDistinct)
    {left right : Row} (first : left ∈ table.rows) (second : right ∈ table.rows)
    (same : left.rowid = right.rowid) : left = right := by
  obtain ⟨i, belowI, atI⟩ := List.mem_iff_getElem.mp first
  obtain ⟨j, belowJ, atJ⟩ := List.mem_iff_getElem.mp second
  have index : i = j := distinct.eq_of_getElem_eq (by simpa using belowI) (by simpa using belowJ) (by
    simp only [List.getElem_map]
    simpa only [atI, atJ] using same)
  subst j
  exact atI.symm.trans atJ

/-- For every database, position and row list, replacing the stored rows leaves
the catalog unchanged. Proof sketch: unfold the record update. -/
theorem Database.setRows_catalog (database : Database) (position : Nat) (rows : List Row) :
    (database.setRows position rows).catalog = database.catalog := by rfl

/-- For every list of columns and every second list with the same affinities, in order, and every row that is
stored in the form of the second list ({name}`Row.Stored`): the row is stored in the form of the first list. In plain
words, whether a cell is in stored form depends on the affinity of its column only. Proof sketch: the column at a
position of the first list has the affinity that the second list gives at the position. -/
theorem Row.Stored.of_affinities {columns other : List CatalogColumn} {row : Row}
    (same : columns.map CatalogColumn.affinity = other.map CatalogColumn.affinity) (stored : row.Stored other) :
    row.Stored columns := by
  intro position column value atColumn atValue
  have mapped := congrArg (·[position]?) same
  simp only [List.getElem?_map, atColumn, Option.map_some] at mapped
  obtain ⟨partner, atPartner, affinity⟩ := Option.map_eq_some_iff.mp mapped.symm
  rw [← affinity]
  exact stored position partner value atPartner atValue

/-! Proofs about reading a table at a known position for clients reasoning about schema changes. -/


/-- Filtering changes only the stored rows and retains their relative order.
Proof sketch: Expand the table update to see that it replaces only the rows. -/
theorem Table.filterRows_eq (table : Table) (keep : Row → Bool) :
    table.filterRows keep = { table with rows := table.rows.filter keep } := by rfl


/-- For every database and position of a table in it, the catalog has that table's entry at the position
({name}`Catalog.tableAt`). Proof sketch: {name}`Database.table` maps the entry of the catalog. -/
theorem Database.tableAt_of_table {database : Database} {target : Nat} {table : Table}
    (present : database.table target = some table) : database.catalog.tableAt target = some table.shape := by
  unfold Database.table at present
  cases found : database.catalog.tableAt target with
  | none => simp [found] at present
  | some shape => simp [found] at present; rw [← present]

/-- For every table and predicate, filtering the table keeps precisely the rows selected
by the predicate, in their original order. Proof sketch: project the updated rows field. -/
theorem Table.filterRows_rows (table : Table) (keep : Row → Bool) :
    (table.filterRows keep).rows = table.rows.filter keep := by rfl

/-- At every catalog position, {name}`Catalog.tableAt` returns the shape of the table
there, or none if the position is absent or holds a different object.
Proof sketch: unfold the lookup and retain its cases on the catalog entry. -/
theorem Catalog.tableAt_eq (catalog : Catalog) (position : Nat) :
    catalog.tableAt position =
    match catalog[position]? with
    | some { entry := .table table, .. } => some table
    | some { entry := .index _, .. } | some { entry := .view _, .. } | some { entry := .trigger _, .. } => none
    | none => none := by rfl

/-- At every position, {name}`Database.table` pairs the table shape with the stored rows,
defaulting to an empty list if no row list exists. A position without a table has no view.
Proof sketch: unfold the table lookup. -/
theorem Database.table_eq (database : Database) (position : Nat) :
    database.table position = (database.catalog.tableAt position).map fun shape =>
      { shape, rows := database.rows.getD position [] } := by rfl

/-- For every row and list of extra cells, appending cells keeps the rowid
and extends the values in order. Proof sketch: unfold the row update. -/
theorem Row.appendValues_eq (row : Row) (extra : List Value) :
    row.appendValues extra = { row with values := row.values ++ extra } := by rfl

/-- For every table and list of requested names, projection reads the corresponding
cell of each row, keeping its rowid. Proof sketch: unfold the projection. -/
theorem Table.project_eq (table : Table) (names : List Identifier) :
    table.project names = table.rows.map fun row => (row.rowid, names.map fun name => do
      let index ← columnPosition table.shape.columns name
      row.values[index]?) := by rfl

/-- A catalog is valid precisely when its support check succeeds.
Proof sketch: unfold validity. -/
theorem Catalog.valid_iff_supported (limits : Limits) (catalog : Catalog) :
    catalog.Valid limits ↔ catalog.supported limits = true := by rfl

/-! Proofs about admission of tables and databases for clients reasoning about schema changes. -/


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
satisfy {name}`Value.Stored` at its column affinity. Proof sketch: unfold {name}`Row.Stored`. -/
theorem Row.Stored_iff (columns : List CatalogColumn) (row : Row) :
    row.Stored columns ↔ ∀ (position : Nat) (column : CatalogColumn) (value : Value),
        columns[position]? = some column → row.values[position]? = some value →
        Value.Stored column.affinity value := Iff.rfl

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

/-- For the given limits and database: the catalog is valid under the limits ({name}`Catalog.Valid`). It is the
atom "catalog supported" of {name}`Database.Admitted`, with the limits of the profile. -/
abbrev Database.CatalogSupported (limits : Limits) (database : Database) : Prop := database.catalog.Valid limits

/-- For the given database: the rows are stored ({name}`Database.RowsStored`) and wide
({name}`Database.RowsWide`). It is the invariant of the run theorem of "rows stored", which lists "rows wide". -/
abbrev Database.RowsStoredWide (database : Database) : Prop := database.RowsStored ∧ database.RowsWide

/-- For the given limits and database: the rows are aliased ({name}`Database.RowsAliased`) and the catalog is valid
under the limits ({name}`Database.CatalogSupported`). It is the invariant of the run theorem of "rows aliased", which
lists "catalog supported". -/
abbrev Database.RowsAliasedSupported (limits : Limits) (database : Database) : Prop :=
  database.RowsAliased ∧ database.CatalogSupported limits

/-- For the given profile and property of databases: the database is admitted under the profile
({name}`Database.Admitted`) and has the property. It is the invariant of the run theorems of
{lit}`runScriptAllFrom` for the atoms of slices 2 and 3. -/
abbrev Database.AdmittedWith (profile : Profile) (property : Database → Prop) (database : Database) : Prop :=
  database.Admitted profile ∧ property database

/-- A table property holds vacuously on the empty database because lookup always fails.
Proof sketch: An empty catalog has no table lookup that can succeed. -/
theorem Database.everyTable_empty {property : Nat → Table → Prop} :
    ({} : Database).EveryTable property := by
  intro position table present
  simp [Database.table, Catalog.tableAt] at present

/-- An empty catalog satisfies every profile and has no stored rows to check.
Proof sketch: Combine empty catalog support and row shape with the vacuous table properties. -/
theorem Database.admitted_empty (profile : Profile) : ({} : Database).Admitted profile := by
  exact ⟨(rfl : Catalog.supported profile.limits [] = true), ⟨rfl, fun _ _ => rfl⟩,
    everyTable_empty, everyTable_empty, everyTable_empty, everyTable_empty, everyTable_empty⟩

/-- For every valid catalog under the profile's limits, {name}`Catalog.emptyDatabase`
satisfies {name}`Conforms`, including the empty catalog. Use it as an empty-data
witness; additional invariants require a separate proof. The proof separates
positions with and without a table; empty rows satisfy row validity. -/
theorem Catalog.emptyDatabase_conforms (valid : catalog.Valid profile.limits) :
    Conforms profile catalog catalog.emptyDatabase := by
  have empty : ∀ position, (catalog.map fun _ => ([] : List Row)).getD position [] = [] := by
    intro position
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases catalog[position]? <;> rfl
  refine ⟨rfl, Database.Admitted.ofTables valid ⟨by simp [Catalog.emptyDatabase], fun position _ => empty position⟩ ?_⟩
  intro position table present
  cases found : catalog.tableAt position with
  | none => simp [Catalog.emptyDatabase, Database.table, found] at present
  | some shape =>
    simp only [Catalog.emptyDatabase, Database.table, found, Option.map_some, Option.some.injEq] at present
    subst table
    exact Table.Admitted.ofEmpty (empty position)

/-! The stored form of a row, tested by pairing columns with cells. -/

/-- For every affinity and value, {name}`LiteralData.storedForm` is true
exactly when {name}`Value.Stored` holds. Proof sketch: split by affinity
and value. Only a REAL at NUMERIC affinity bypasses the equality test. -/
theorem LiteralData.storedForm_iff (affinity : Affinity) (value : Value) :
    storedForm affinity value = true ↔ Value.Stored affinity value := by
  cases affinity <;> cases value <;> simp [storedForm, Value.Stored, Value.Normalized]

/-- Decide {name}`Value.Stored` using the executable admission test
{name}`LiteralData.storedForm`. -/
instance Value.decidableStored (affinity : Affinity) (value : Value) :
    Decidable (Value.Stored affinity value) :=
  decidable_of_iff _ (LiteralData.storedForm_iff _ _)

/-- For every column list and row: if {name}`LiteralData.storedForm` holds for every
column/cell pair of the zip, the row is {name}`Row.Stored` for the columns. Use this to
prove stored form of a concrete row by computation, or of an admitted inserted row.
Proof sketch: a position with both a column and a cell gives a pair of the zip. -/
theorem Row.Stored.of_storedForm {columns : List CatalogColumn} {row : Row}
    (all : (columns.zip row.values).all (fun (column, value) => LiteralData.storedForm column.affinity value) = true) :
    row.Stored columns := by
  intro position column value columnAt cellAt
  have pair : (columns.zip row.values)[position]? = some (column, value) := by
    simp [List.getElem?_zip_eq_some, columnAt, cellAt]
  have member := List.mem_of_getElem? pair
  have check := List.all_eq_true.mp all _ member
  simpa [LiteralData.storedForm_iff] using check

/-- For every column list and row: if the row is {name}`Row.Stored` for the columns,
{name}`LiteralData.storedForm` holds for every column/cell pair of the zip. Proof
sketch: a pair of the zip has a position with that column and that cell. -/
theorem Row.Stored.storedForm {columns : List CatalogColumn} {row : Row} (stored : row.Stored columns) :
    (columns.zip row.values).all (fun (column, value) => LiteralData.storedForm column.affinity value) = true := by
  apply List.all_eq_true.mpr
  intro ⟨column, value⟩ member
  obtain ⟨position, pair⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_zip_eq_some] at pair
  simpa [LiteralData.storedForm_iff] using stored position column value pair.1 pair.2

/-- Decide {name}`Row.Stored` by computing {name}`LiteralData.storedForm` over the zip of
columns and cells, so a concrete row's stored form can be proved with {lit}`decide`. -/
instance Row.decidableStored (columns : List CatalogColumn) (row : Row) : Decidable (row.Stored columns) :=
  decidable_of_iff _ ⟨Row.Stored.of_storedForm, Row.Stored.storedForm⟩


/-- For every storage affinity, the NULL cell is in the stored form of the affinity
({name}`LiteralData.storedForm`). Proof sketch: use the storage equation for NULL. -/
theorem storedForm_null (affinity : Affinity) : LiteralData.storedForm affinity .null = true := by
  exact (LiteralData.storedForm_iff _ _).mpr (.inl (Value.store_null _))

/-- For every row that is stored for the columns ({name}`Row.Stored`), column position and column at it: the cell of the
row at the position, or NULL when the row has no cell there, is in the stored form of the column's affinity
({name}`LiteralData.storedForm`). Proof sketch: a present cell is stored by the hypothesis; a missing cell is NULL
({name}`storedForm_null`). -/
theorem Row.Stored.storedForm_getD {columns : List CatalogColumn} {row : Row} (stored : row.Stored columns)
    {index : Nat} {column : CatalogColumn} (columnAt : columns[index]? = some column) :
    LiteralData.storedForm column.affinity (row.values.getD index .null) = true := by
  cases cellAt : row.values[index]? with
  | none => simp [List.getD_eq_getElem?_getD, cellAt, storedForm_null]
  | some cell =>
    simp only [List.getD_eq_getElem?_getD, cellAt, Option.getD_some, LiteralData.storedForm_iff]
    exact stored index column cell columnAt cellAt

/-! The checks that decide the facts of an admitted database (ADR 0022, D1). Each check
computes; a lemma states that it gives {lean}`true` exactly when its fact holds, and a
{lit}`Decidable` instance decides the fact with it, so {lit}`decide +kernel` proves a fact, or
its negation, for a concrete database. -/


/-- For every table at a position of a database, the position is below the catalog's length:
{name}`Database.table` gives no table past the end. Proof sketch: a table comes from a catalog
entry at the position, and a successful list lookup gives the bound. -/
theorem Database.table_lt {database : Database} {position : Nat} {table : Table}
    (present : database.table position = some table) : position < database.catalog.length := by
  unfold Database.table Catalog.tableAt at present
  cases found : database.catalog[position]? with
  | none => simp [found] at present
  | some _ => exact (List.getElem?_eq_some_iff.mp found).1

/-- Check a property at every table of a database: for each catalog position, the check of the
table there, and {lean}`true` at a position without a table. -/
def Database.everyTable (check : Nat → Table → Bool) (database : Database) : Bool :=
  (List.range database.catalog.length).all fun position => (database.table position).all (check position)

/-- For every check and property that agree at each position and table, and every database,
{name}`Database.everyTable` of the check is {lean}`true` exactly when the database satisfies
{name}`Database.EveryTable` of the property. Proof sketch: every table is at a position below
the catalog's length ({name}`Database.table_lt`). -/
theorem Database.everyTable_iff {check : Nat → Table → Bool} {property : Nat → Table → Prop}
    (agree : ∀ position table, check position table = true ↔ property position table) (database : Database) :
    database.everyTable check = true ↔ database.EveryTable property := by
  simp only [Database.everyTable, List.all_eq_true, List.mem_range]
  constructor
  · intro all position table present
    have checked := all position (Database.table_lt present)
    rw [present] at checked
    exact (agree position table).mp (by simpa using checked)
  · intro every position _
    cases present : database.table position with
    | none => rfl
    | some table => simpa using (agree position table).mpr (every position table present)

/-- Decide {name}`Database.EveryTable` with {name}`Database.everyTable` of the given check. -/
def Database.decideEveryTable {property : Nat → Table → Prop} (check : Nat → Table → Bool)
    (agree : ∀ position table, check position table = true ↔ property position table) (database : Database) :
    Decidable (database.EveryTable property) :=
  decidable_of_iff _ (Database.everyTable_iff agree database)

/-- Check {name}`Table.RowidsInRange`: each rowid satisfies {name}`LiteralData.boundedInteger`. -/
def Table.rowidsInRange (table : Table) : Bool := table.rows.all (LiteralData.boundedInteger ·.rowid)

/-- Check {name}`Table.RowsWide`: each row has as many cells as the table has columns. -/
def Table.rowsWide (table : Table) : Bool := table.rows.all (·.values.length == table.shape.columns.length)

/-- Check {name}`Table.RowsStored`: each row satisfies {name}`Row.Stored`, decided by
{name}`Row.decidableStored`. -/
def Table.rowsStored (table : Table) : Bool := table.rows.all fun row => decide (row.Stored table.shape.columns)

/-- Check {name}`Table.RowsAliased`: with a rowid alias, each row's cell there is its rowid. -/
def Table.rowsAliased (table : Table) : Bool :=
  table.rows.all fun row => table.shape.rowidAlias.all fun position => row.values[position]? == some (.integer row.rowid)

/-- For every table, {name}`LiteralData.rowidsDistinct` is {lean}`true` exactly when the table
satisfies {name}`Table.RowidsDistinct`. -/
theorem Table.rowidsDistinct_iff (table : Table) : LiteralData.rowidsDistinct table = true ↔ table.RowidsDistinct := by
  simp [LiteralData.rowidsDistinct, Table.RowidsDistinct]

/-- For every table, {name}`Table.rowidsInRange` is {lean}`true` exactly when the table
satisfies {name}`Table.RowidsInRange`. -/
theorem Table.rowidsInRange_iff (table : Table) : table.rowidsInRange = true ↔ table.RowidsInRange := by
  simp [Table.rowidsInRange, Table.RowidsInRange, LiteralData.boundedInteger_iff, validRowid]

/-- For every table, {name}`Table.rowsWide` is {lean}`true` exactly when the table satisfies
{name}`Table.RowsWide`. -/
theorem Table.rowsWide_iff (table : Table) : table.rowsWide = true ↔ table.RowsWide := by
  simp [Table.rowsWide, Table.RowsWide]

/-- For every table, {name}`Table.rowsStored` is {lean}`true` exactly when the table satisfies
{name}`Table.RowsStored`. -/
theorem Table.rowsStored_iff (table : Table) : table.rowsStored = true ↔ table.RowsStored := by
  simp [Table.rowsStored, Table.RowsStored]

/-- For every table, {name}`Table.rowsAliased` is {lean}`true` exactly when the table satisfies
{name}`Table.RowsAliased`. -/
theorem Table.rowsAliased_iff (table : Table) : table.rowsAliased = true ↔ table.RowsAliased := by
  simp only [Table.rowsAliased, Table.RowsAliased, Row.Aliased, List.all_eq_true]
  refine forall_congr' fun row => imp_congr_right fun _ => ?_
  cases table.shape.rowidAlias <;> simp

/-- Decide {name}`Database.RowidsDistinct` with {name}`LiteralData.rowidsDistinct`. -/
instance Database.decidableRowidsDistinct (database : Database) : Decidable database.RowidsDistinct :=
  database.decideEveryTable (fun _ table => LiteralData.rowidsDistinct table) fun _ => Table.rowidsDistinct_iff
/-- Decide {name}`Database.RowidsInRange` with {name}`Table.rowidsInRange`. -/
instance Database.decidableRowidsInRange (database : Database) : Decidable database.RowidsInRange :=
  database.decideEveryTable (fun _ table => table.rowidsInRange) fun _ => Table.rowidsInRange_iff
/-- Decide {name}`Database.RowsWide` with {name}`Table.rowsWide`. -/
instance Database.decidableRowsWide (database : Database) : Decidable database.RowsWide :=
  database.decideEveryTable (fun _ table => table.rowsWide) fun _ => Table.rowsWide_iff
/-- Decide {name}`Database.RowsStored` with {name}`Table.rowsStored`. -/
instance Database.decidableRowsStored (database : Database) : Decidable database.RowsStored :=
  database.decideEveryTable (fun _ table => table.rowsStored) fun _ => Table.rowsStored_iff
/-- Decide {name}`Database.RowsAliased` with {name}`Table.rowsAliased`. -/
instance Database.decidableRowsAliased (database : Database) : Decidable database.RowsAliased :=
  database.decideEveryTable (fun _ table => table.rowsAliased) fun _ => Table.rowsAliased_iff

/-- Check {name}`Database.RowsShaped`: one row list for each catalog object, and an empty list
at each position below the end that holds no table. -/
def Database.rowsShaped (database : Database) : Bool :=
  database.rows.length == database.catalog.length &&
    (List.range database.rows.length).all fun position =>
      (database.catalog.tableAt position).isSome || (database.rows.getD position []).isEmpty

/-- For every database, {name}`Database.rowsShaped` is {lean}`true` exactly when the database
satisfies {name}`Database.RowsShaped`. Proof sketch: past the end of {lit}`rows`,
{lit}`List.getD` gives the empty list. -/
theorem Database.rowsShaped_iff (database : Database) : database.rowsShaped = true ↔ database.RowsShaped := by
  simp only [Database.rowsShaped, Database.RowsShaped, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Option.isSome_iff_ne_none, List.isEmpty_iff]
  refine and_congr_right fun _ => ⟨fun all position absent => ?_, fun every position _ => ?_⟩
  · by_cases below : position < database.rows.length
    · exact (all position below).resolve_left (by simpa using absent)
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : database.rows.length ≤ position)]
  · by_cases absent : database.catalog.tableAt position = none
    · exact Or.inr (every position absent)
    · exact Or.inl absent

/-- Decide {name}`Database.RowsShaped` with {name}`Database.rowsShaped`. -/
instance Database.decidableRowsShaped (database : Database) : Decidable database.RowsShaped :=
  decidable_of_iff _ database.rowsShaped_iff

/-- Decide {name}`Database.Admitted` through the decisions of its fields. -/
instance Database.decidableAdmitted (profile : Profile) (database : Database) : Decidable (database.Admitted profile) :=
  decidable_of_iff (database.catalog.Valid profile.limits ∧ database.RowsShaped ∧ database.RowidsDistinct ∧
      database.RowidsInRange ∧ database.RowsWide ∧ database.RowsStored ∧ database.RowsAliased)
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-- For every table whose rows are two lists one after the other, and a row of each list with the same rowid: the
rowids of the table are not distinct ({name}`LiteralData.rowidsDistinct`). In plain words, a new row whose rowid a
stored row has makes the table fail the check of distinct rowids. Each pair of rows at two positions is such a split
of the rows, so the theorem covers every repeated rowid. Proof sketch: the rowids of the two lists are not disjoint,
so the list of all rowids has a duplicate. -/
theorem LiteralData.rowidsDistinct_eq_false_of_repeated {table : Table} {before after : List Row} {old new : Row}
    (split : table.rows = before ++ after) (stored : old ∈ before) (added : new ∈ after)
    (same : old.rowid = new.rowid) : LiteralData.rowidsDistinct table = false := by
  unfold LiteralData.rowidsDistinct
  rw [split, List.map_append, decide_eq_false_iff_not, List.nodup_append]
  rintro ⟨-, -, disjoint⟩
  exact disjoint old.rowid (List.mem_map_of_mem stored) new.rowid (List.mem_map_of_mem added) same

/-- If every rowid passes the integer bound check, the table has rowids in range.
Proof sketch: combine the checks and apply the table characterization. -/
theorem Table.rowidsInRange_of_bounded (table : Table)
    (bounded : ∀ row ∈ table.rows, LiteralData.boundedInteger row.rowid = true) : table.RowidsInRange :=
  (Table.rowidsInRange_iff table).mp (List.all_eq_true.mpr bounded)

end Belay.Sqlite.Model
