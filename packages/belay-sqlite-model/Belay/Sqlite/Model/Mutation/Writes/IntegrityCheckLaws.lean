module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Catalog.KeyReadLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.RowwiseLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import Belay.Sqlite.Model.Query.Calm.IntegrityCheckLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Query.Calm.PragmaRunLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Resolution.Ddl.KeyLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-! The write constraints characterized by an integrity check of all cells. -/

namespace Belay.Sqlite.Model

/-- For every table name, table and row: the row has no failure of its cells
({name}`Table.cellFailures`) exactly when, in the pairs of a column and a cell, no NOT NULL
column holds NULL, the row fits the types ({name}`LiteralData.typesFit`) and it satisfies the
CHECK constraints ({name}`LiteralData.checksHold`).
Proof sketch: apply {name}`Table.cellFailures_iff_checks`, whose type check is the
definition of {name}`LiteralData.typesFit`. -/
theorem Table.cellFailures_eq_nil (name : Identifier) (table : Table) (row : Row) :
    table.cellFailures name row = [] ↔
      ((table.shape.columns.zip row.values).all fun (column, value) => !column.notNull || value != .null) = true ∧
        LiteralData.typesFit table.shape row = true ∧ LiteralData.checksHold table.shape row = true := by
  exact Table.cellFailures_iff_checks name table row

/-- For every table name and table: no row of the table in scan order has a failure of its
cells exactly when the table satisfies {name}`Table.NotNull`, {name}`Table.TypesFit` and
{name}`Table.ChecksHold`. Proof sketch: the scan is a permutation of the rows
({name}`Table.scanRows_perm`), and each fact is the check of {name}`Table.cellFailures_eq_nil`
over every row ({name}`Table.notNullRows_iff` and the others). -/
theorem Table.cellFailures_scan (name : Identifier) (table : Table) :
    (∀ row ∈ table.scanRows, table.cellFailures name row = []) ↔ table.NotNull ∧ table.TypesFit ∧ table.ChecksHold := by
  rw [← Table.notNullRows_iff, ← Table.typedRows_iff, ← Table.checkedRows_iff]
  simp only [LiteralData.notNullRows, LiteralData.typedRows, LiteralData.checkedRows, List.all_eq_true,
    table.scanRows_perm.mem_iff, Table.cellFailures_eq_nil]
  exact ⟨fun all => ⟨fun row member => (all row member).1, fun row member => (all row member).2.1,
      fun row member => (all row member).2.2⟩,
    fun ⟨nulls, types, checks⟩ row member => ⟨nulls row member, types row member, checks row member⟩⟩

/-! The laws of the key conflicts of {lit}`integrity_check` (ADR 0019, D2): in a row with no NULL
in a NOT NULL column, an entry conflicts exactly when the keys are equal for the writes
({lit}`LiteralData.keyEqual`), which is symmetric; and in an admitted table no two rows have
equal rowid aliases, which have no index to check. -/

/-- For every key and two rows, {name}`LiteralData.keyEqual` does not depend on the order of the
rows.
Proof sketch: the filters are a conjunction, and each term compares with {name}`keyCellsEqual_comm`.
-/
theorem keyEqual_comm (key : UniqueKey) (first second : Row) :
    LiteralData.keyEqual key first second = LiteralData.keyEqual key second first := by
  unfold LiteralData.keyEqual
  rw [Bool.and_comm (LiteralData.keyApplies key first)]
  congr 1
  congr 1
  funext term
  cases LiteralData.termValue first term.term <;> cases LiteralData.termValue second term.term <;>
    simp [keyCellsEqual_comm]

/-- For every columns, key and two rows such that the first row holds no NULL in a NOT NULL
column (at each position with a NOT NULL column, its cell, if any, is not NULL): the entries
conflict for {lit}`integrity_check` ({name}`entryConflict`) exactly when the keys are equal for
the writes ({name}`LiteralData.keyEqual`). Proof sketch: a NULL term of the first row is then not
a NOT NULL column, so both sides are false; otherwise each term compares the same. -/
theorem entryConflict_eq_keyEqual (columns : List CatalogColumn) (key : UniqueKey) (first second : Row)
    (clean : ∀ position column, columns[position]? = some column → column.notNull = true →
      LiteralData.read first position ≠ some .null) :
    entryConflict columns key first second = LiteralData.keyEqual key first second := by
  rw [entryConflict_eq_cells columns key first second clean]
  rfl

/-- For every admitted table ({name}`Table.Admitted`) with the rowid alias at {lit}`position`: no
two rows of the table, in either order of the list, have equal keys on the alias
({name}`LiteralData.keyEqual`). Proof sketch: the alias holds the rowid ({name}`Row.Aliased`),
integers are equal under a collation only when they are equal, and the rowids are distinct. -/
theorem Table.aliasKeyUnique {table : Table} {position : Nat} (admitted : table.Admitted)
    (alias : table.shape.rowidAlias = some position) :
    table.rows.Pairwise fun first second =>
      LiteralData.keyEqual (UniqueKey.ofColumns table.shape.columns [position]) first second = false := by
  have distinct := (Table.rowidsDistinct_iff_nodup table).mp admitted.rowidsDistinct
  have aliased := (Table.RowsAliased_iff_forall table).mp admitted.rowsAliased
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at distinct
  refine distinct.imp_of_mem fun {first second} firstMember secondMember different => ?_
  have firstCell := (Row.Aliased_iff _ _).mp (aliased first firstMember) position alias
  have secondCell := (Row.Aliased_iff _ _).mp (aliased second secondMember) position alias
  cases equal : LiteralData.keyEqual (UniqueKey.ofColumns table.shape.columns [position]) first second
  · rfl
  · simp [LiteralData.keyEqual, UniqueKey.ofColumns_eq, LiteralData.termValue_eq, firstCell,
      secondCell, LiteralData.keyCellsEqual_iff] at equal
    exact absurd (Collation.compare_integer_eq _ _ _ equal.2) different

/-! Characterize per-row integrity checks by the keys that writes compare. -/

/-- For every condition, relation and list: the relation holds for every two items of the list
under the condition exactly when, under the condition, it holds for every two items.
Proof sketch: both sides are statements about every sublist of two items. -/
theorem pairwise_imp_iff {α} {condition : Prop} {relation : α → α → Prop} {items : List α} :
    items.Pairwise (fun a b => condition → relation a b) ↔ (condition → items.Pairwise relation) := by
  simp only [List.pairwise_iff_forall_sublist]
  constructor
  · intro all holds a b sub
    exact all sub holds
  · intro all a b sub holds
    exact all holds sub

/-- For every list of choices, relation for each choice and list: every two items are related
for every choice exactly when, for every choice, every two items are related.
Proof sketch: both sides are statements about every sublist of two items, with the quantifiers
swapped. -/
theorem pairwise_forall_iff {α β} {choices : List β} {relation : β → α → α → Prop} {items : List α} :
    items.Pairwise (fun a b => ∀ choice ∈ choices, relation choice a b) ↔
      ∀ choice ∈ choices, items.Pairwise (relation choice) := by
  simp only [List.pairwise_iff_forall_sublist]
  constructor
  · intro all choice member a b sub
    exact all sub choice member
  · intro all a b sub choice member
    exact all choice member sub

/-- For every table, quick flag, two rows of a table with {name}`Table.NotNull` and indexes: the
rows are in order for integrity checking ({name}`Table.orderConflict`) and in every index,
neither entry is followed by an equal entry of the other row ({name}`Table.entryDuplicated`),
exactly when both hold:

* without {lit}`quick`, in a {lit}`WITHOUT ROWID` table with a primary key, their primary keys
  are not equal ({name}`LiteralData.keyEqual`);
* without {lit}`quick`, for every index, their keys on it are not equal.
Proof sketch: the conflicts are the equal keys of the writes ({name}`entryConflict_eq_keyEqual`),
and one of the two entries comes after the other ({name}`Table.entryFollows_total`); a skipped
order check has a NULL first key cell of the second row, so the keys are not equal. -/
theorem Table.conflicts_iff {table : Table} (notNull : table.NotNull) (quick : Bool) (indexes : List CheckedIndex)
    {first second : Row} (firstMember : first ∈ table.rows) (secondMember : second ∈ table.rows) :
    (table.orderConflict quick first second = false ∧ ∀ checked ∈ indexes,
        table.entryDuplicated quick checked first second true = false ∧
          table.entryDuplicated quick checked second first false = false) ↔
      ((quick = false → table.shape.withoutRowid = true → table.shape.primaryKey ≠ [] →
          LiteralData.keyEqual (UniqueKey.ofColumns table.shape.columns table.shape.primaryKey) first second = false) ∧
        (quick = false → ∀ checked ∈ indexes, LiteralData.keyEqual checked.key first second = false)) := by
  have clean := notNull.clean firstMember
  have order : table.orderConflict quick first second = false ↔ (quick = false → table.shape.withoutRowid = true →
      table.shape.primaryKey ≠ [] →
      LiteralData.keyEqual (UniqueKey.ofColumns table.shape.columns table.shape.primaryKey) first second = false) := by
    rw [Table.orderConflict_eq]
    dsimp only
    rw [entryConflict_eq_keyEqual _ _ _ _ clean]
    cases primary : table.shape.primaryKey with
    | nil => simp [UniqueKey.ofColumns_eq]
    | cons position rest =>
      rw [UniqueKey.ofColumns_eq]
      simp only [List.map_cons, LiteralData.termValue_eq]
      by_cases skipped : second.values[position]? = some .null
      · have unequal : LiteralData.keyEqual
            (UniqueKey.ofColumns table.shape.columns (position :: rest)) first second = false := by
          simp only [LiteralData.keyEqual, UniqueKey.ofColumns_eq, List.map_cons, List.all_cons,
            LiteralData.termValue_eq, skipped]
          cases first.values[position]? <;> simp [LiteralData.keyCellsEqual_iff]
        simp only [UniqueKey.ofColumns_eq, List.map_cons] at unequal
        simp [skipped, unequal]
      · cases quick <;> cases table.shape.withoutRowid <;> simp [skipped]
  have index : ∀ checked ∈ indexes, (table.entryDuplicated quick checked first second true = false ∧
      table.entryDuplicated quick checked second first false = false) ↔
      (quick = false → LiteralData.keyEqual checked.key first second = false) := by
    intro checked _
    rw [Table.entryDuplicated_eq, Table.entryDuplicated_eq]
    rw [entryConflict_eq_keyEqual _ _ _ _ clean, entryConflict_eq_keyEqual _ _ _ _ (notNull.clean secondMember),
      keyEqual_comm _ second first]
    cases quick <;> cases LiteralData.keyEqual checked.key first second <;>
      rcases table.entryFollows_total checked first second with follows | follows <;> simp [follows]
  rw [order]
  exact and_congr_right fun _ => ⟨fun all unquick checked found => (index checked found).mp (all checked found) unquick,
    fun all checked found => (index checked found).mpr fun unquick => all unquick checked found⟩

/-! The laws of {lit}`PRAGMA integrity_check` and {lit}`PRAGMA quick_check` (ADR 0019, D2): over
an admitted database, a check pragma gives the one row {lit}`ok` exactly when the facts of a
valid database hold ({lit}`Database.NotNull`, {lit}`Database.ChecksHold`, {lit}`Database.TypesFit`,
and for {lit}`integrity_check` {lit}`Database.KeysUnique`), for every table or for the named one,
with each row limit.

SQLite also checks the stored form of each cell of a table that is not {lit}`STRICT`, which
{lit}`Table.RowsStored` of an admitted table makes true, so the model does not give those rows.
SQLite computes a {lit}`VIRTUAL` column for its NOT NULL and type checks; the model reads its
cell. The two agree in each database that the statements reach, but no fact of an admitted
database says so. -/

/-- For every quick flag, catalog, position, table name and admitted table ({name}`Table.Admitted`):
the table gives no failures with the indexes of {name}`Catalog.checkedIndexes`
({name}`Table.checkFailures`) exactly when all of these hold:

* {name}`Table.NotNull`, {name}`Table.TypesFit` and {name}`Table.ChecksHold`;
* without {lit}`quick`, {name}`Table.KeysUnique` of the unique keys of the table in the catalog
  ({name}`Catalog.uniqueKeys`).

Proof sketch: the cells give the first three facts ({name}`Table.cellFailures_scan`). With them,
the conflicts are the equal keys of the writes ({name}`Table.conflicts_iff`), symmetric, so the
scan order does not matter. Each unique key is the key of a checked index, the primary key of a
{lit}`WITHOUT ROWID` table, which the order check covers, or the rowid alias, which an admitted
table keeps unique ({name}`Table.aliasKeyUnique`). -/
theorem Table.checkFailures_eq_nil (quick : Bool) (catalog : Catalog) (position : Nat) (name : Identifier)
    {table : Table} (admitted : table.Admitted) :
    table.checkFailures quick name (catalog.checkedIndexes position name table.shape) = [] ↔
      table.NotNull ∧ table.TypesFit ∧ table.ChecksHold ∧
        (quick = false → table.KeysUnique (catalog.uniqueKeys position table.shape)) := by
  rw [Table.checkFailures_eq]
  rw [Table.failuresFrom_eq_nil, Table.cellFailures_scan]
  simp only [List.not_mem_nil, false_implies, implies_true, true_and]
  let primary := UniqueKey.ofColumns table.shape.columns table.shape.primaryKey
  let indexes := catalog.checkedIndexes position name table.shape
  have scan : ∀ (notNull : table.NotNull), (table.scanRows.Pairwise fun a b => table.orderConflict quick a b = false ∧
      ∀ checked ∈ indexes, table.entryDuplicated quick checked a b true = false ∧
        table.entryDuplicated quick checked b a false = false) ↔
      (quick = false → table.shape.withoutRowid = true → table.shape.primaryKey ≠ [] →
          table.rows.Pairwise fun a b => LiteralData.keyEqual primary a b = false) ∧
        (quick = false → ∀ checked ∈ indexes, table.rows.Pairwise fun a b => LiteralData.keyEqual checked.key a b = false) := by
    intro notNull
    rw [List.Pairwise.iff_of_mem fun first second => Table.conflicts_iff notNull quick indexes
      (table.scanRows_perm.mem_iff.mp first) (table.scanRows_perm.mem_iff.mp second)]
    rw [List.Perm.pairwise_iff (fun {a b} related => ⟨fun unquick rowid nonempty =>
        (keyEqual_comm _ _ _).trans (related.1 unquick rowid nonempty),
      fun unquick checked found => (keyEqual_comm _ _ _).trans (related.2 unquick checked found)⟩) table.scanRows_perm]
    simp only [List.pairwise_and_iff, pairwise_imp_iff, pairwise_forall_iff]
    exact Iff.rfl
  constructor
  · rintro ⟨⟨notNull, types, checks⟩, pairs⟩
    obtain ⟨order, unique⟩ := (scan notNull).mp pairs
    refine ⟨notNull, types, checks, fun unquick key member => ?_⟩
    rcases Catalog.of_mem_uniqueKeys (name := name) member with ⟨checked, found, rfl⟩ | ⟨nonempty, rfl⟩
    · exact unique unquick checked found
    · cases rowid : table.shape.withoutRowid
      · cases indexed : table.shape.primaryIndexed
        · obtain ⟨alias, isAlias, isPrimary⟩ := CatalogTable.alias_of_not_indexed nonempty indexed
          rw [isPrimary]
          exact Table.aliasKeyUnique admitted isAlias
        · obtain ⟨checked, found, key⟩ := Catalog.checked_of_primary (catalog := catalog) (position := position)
            (name := name) indexed rowid
          rw [← key]
          exact unique unquick checked found
      · exact order unquick rowid nonempty
  · rintro ⟨notNull, types, checks, keys⟩
    refine ⟨⟨notNull, types, checks⟩, (scan notNull).mpr ⟨fun unquick _ nonempty => ?_, fun unquick checked found => ?_⟩⟩
    · exact keys unquick _ (Catalog.primary_mem_uniqueKeys catalog position nonempty)
    · exact keys unquick _ (Catalog.key_mem_uniqueKeys found)

/-- For every profile, admitted database ({name}`Database.Admitted`), quick flag, limit and table
at a position: the rows of the check pragma of that table ({name}`Resolved.PragmaRows.rowsOn`) are
the one row {lit}`ok` exactly when the table satisfies {name}`Table.NotNull`,
{name}`Table.TypesFit` and {name}`Table.ChecksHold`, and without {lit}`quick` also
{name}`Table.KeysUnique` of its unique keys in the catalog. The other tables do not matter.
Proof sketch: the rows are {name}`Database.checkRows` of the one position
({name}`Database.checkRows_ok_iff`), and the table is admitted ({name}`Table.checkFailures_eq_nil`).
-/
theorem Database.tableCheck_ok_iff {profile : Profile} {database : Database} (admitted : database.Admitted profile)
    (quick : Bool) (limit : Nat) {position : Nat} {table : Table} (present : database.table position = some table) :
    (Resolved.PragmaRows.check quick limit (some position)).rowsOn database = some [[.text checkOk]] ↔
      table.NotNull ∧ table.TypesFit ∧ table.ChecksHold ∧
        (quick = false → table.KeysUnique (database.catalog.uniqueKeys position table.shape)) := by
  rw [Database.checkPragma_ok_iff]
  simp only [List.mem_singleton, forall_eq, present, Option.some.injEq, forall_eq']
  rw [Database.tableFailures_eq]
  exact Table.checkFailures_eq_nil quick database.catalog position _ (admitted.table present)

/-- For every profile, admitted database ({name}`Database.Admitted`), quick flag and limit: the
rows of the check pragma of every table ({name}`Resolved.PragmaRows.rowsOn`) are the one row
{lit}`ok` exactly when the database satisfies {name}`Database.NotNull`,
{name}`Database.ChecksHold` and {name}`Database.TypesFit`, and without {lit}`quick` also
{name}`Database.KeysUnique`.
Proof sketch: every table at a position is below the catalog length ({name}`Database.table_lt`) and
admitted, so {name}`Table.checkFailures_eq_nil` applies at each table, and the facts of the database
are the facts of each table. -/
theorem Database.check_ok_iff {profile : Profile} {database : Database} (admitted : database.Admitted profile)
    (quick : Bool) (limit : Nat) :
    (Resolved.PragmaRows.check quick limit none).rowsOn database = some [[.text checkOk]] ↔
      database.NotNull ∧ database.ChecksHold ∧ database.TypesFit ∧ (quick = false → database.KeysUnique) := by
  rw [Database.checkPragma_ok_iff]
  simp only [List.mem_range]
  have tables : (∀ position, position < database.catalog.length → ∀ found, database.table position = some found →
      database.tableFailures quick position found = []) ↔
      ∀ position found, database.table position = some found → found.NotNull ∧ found.TypesFit ∧ found.ChecksHold ∧
        (quick = false → found.KeysUnique (database.catalog.uniqueKeys position found.shape)) :=
    by
      simp only [Database.tableFailures_eq]
      exact
        ⟨fun all position found present => (Table.checkFailures_eq_nil quick database.catalog position _
            (admitted.table present)).mp (all position (Database.table_lt present) found present),
          fun all position _ found present => (Table.checkFailures_eq_nil quick database.catalog position _
            (admitted.table present)).mpr (all position found present)⟩
  rw [tables]
  rw [Database.NotNull_iff, Database.TypesFit_iff]
  simp only [Database.ChecksHold, Database.KeysUnique, Database.EveryTable_iff]
  exact ⟨fun all => ⟨fun position found present => (all position found present).1,
      fun position found present => (all position found present).2.2.1,
      fun position found present => (all position found present).2.1,
      fun unquick position found present => (all position found present).2.2.2 unquick⟩,
    fun ⟨notNull, checks, types, keys⟩ position found present => ⟨notNull position found present,
      types position found present, checks position found present,
      fun unquick => keys unquick position found present⟩⟩

/-- For every profile, admitted database and limit: {lit}`PRAGMA integrity_check` gives the one
row {lit}`ok` ({name}`Resolved.PragmaRows.rowsOn`) exactly when the database satisfies
{name}`Database.NotNull`, {name}`Database.ChecksHold`, {name}`Database.TypesFit` and
{name}`Database.KeysUnique`. -/
theorem Database.integrityCheck_ok_iff {profile : Profile} {database : Database} (admitted : database.Admitted profile)
    (limit : Nat) :
    (Resolved.PragmaRows.check false limit none).rowsOn database = some [[.text checkOk]] ↔
      database.NotNull ∧ database.ChecksHold ∧ database.TypesFit ∧ database.KeysUnique := by
  simp [Database.check_ok_iff admitted]

/-- For every profile, admitted database and limit: {lit}`PRAGMA quick_check` gives the one row
{lit}`ok` ({name}`Resolved.PragmaRows.rowsOn`) exactly when the database satisfies
{name}`Database.NotNull`, {name}`Database.ChecksHold` and {name}`Database.TypesFit`. -/
theorem Database.quickCheck_ok_iff {profile : Profile} {database : Database} (admitted : database.Admitted profile)
    (limit : Nat) :
    (Resolved.PragmaRows.check true limit none).rowsOn database = some [[.text checkOk]] ↔
      database.NotNull ∧ database.ChecksHold ∧ database.TypesFit := by
  simp [Database.check_ok_iff admitted]

end Belay.Sqlite.Model
