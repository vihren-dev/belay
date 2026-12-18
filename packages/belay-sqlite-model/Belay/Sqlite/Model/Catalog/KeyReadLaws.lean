module

public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import all Belay.Sqlite.Model.Catalog.DatabaseData

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Each index supplies its terms and filter to its unique key.
Proof sketch: unfold {name}`CatalogIndex.uniqueKey`. -/
theorem CatalogIndex.uniqueKey_eq (index : CatalogIndex) :
    index.uniqueKey =
      { terms := index.keys, filter := index.filter } := by rfl

/-- For each column list and list of positions, the unfiltered key uses the collation
of each selected column and defaults to BINARY for absent columns.
Proof sketch: unfold {name}`UniqueKey.ofColumns`. -/
theorem UniqueKey.ofColumns_eq (columns : List CatalogColumn) (positions : List Nat) :
    UniqueKey.ofColumns columns positions =
      { terms := positions.map fun position =>
          { term := .column position, collation := (columns[position]?.map (·.collation)).getD .binary } } := by rfl

/-- For each catalog, position and table, the declared keys come first, followed by
the unique indexes at that position in catalog order.
Proof sketch: unfold {name}`Catalog.uniqueKeys`. -/
theorem Catalog.uniqueKeys_eq (catalog : Catalog) (position : Nat) (table : CatalogTable) :
    catalog.uniqueKeys position table =
      ((if table.primaryKey.isEmpty then [] else [table.primaryKey]) ++ table.uniqueKeys).map
          (UniqueKey.ofColumns table.columns) ++
        catalog.filterMap fun object => match object.entry with
          | .index index => if index.table == position && index.unique then some index.uniqueKey else none
          | .table _ | .view _ | .trigger _ => none := by rfl

/-- For every catalog, position, table and list of column positions: if the list is a {lit}`UNIQUE` constraint of the
table ({name}`CatalogTable.uniqueKeys`), the key of these columns under their collations ({name}`UniqueKey.ofColumns`)
is a unique key of the table ({name}`Catalog.uniqueKeys`). Proof sketch: the keys of the table list the keys of its
constraints first. -/
theorem Catalog.ofColumns_mem_uniqueKeys_of_unique (catalog : Catalog) (position : Nat) (table : CatalogTable)
    {columns : List Nat} (declared : columns ∈ table.uniqueKeys) :
    UniqueKey.ofColumns table.columns columns ∈ catalog.uniqueKeys position table :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ declared))

/-- For every catalog, position and table with a {lit}`PRIMARY KEY`: the key of the columns of the primary key under their
collations ({name}`UniqueKey.ofColumns`) is a unique key of the table ({name}`Catalog.uniqueKeys`). Proof sketch: the
keys of the table list its primary key first. -/
theorem Catalog.ofColumns_mem_uniqueKeys_of_primaryKey (catalog : Catalog) (position : Nat) (table : CatalogTable)
    (declared : table.primaryKey.isEmpty = false) :
    UniqueKey.ofColumns table.columns table.primaryKey ∈ catalog.uniqueKeys position table := by
  refine List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ ?_))
  simp [declared]

/-- For every catalog, position, catalog table and index of the catalog that is on the position and is
unique: the key of the index is one of the unique keys of the table at the position
({name}`Catalog.uniqueKeys`). Proof sketch: the unique indexes of the catalog on the position are the last part of
the list, and the index is one of them. -/
theorem CatalogIndex.uniqueKey_mem_uniqueKeys {catalog : Catalog} {name : Identifier} {index : CatalogIndex}
    (indexed : ({ name, entry := .index index } : CatalogObject) ∈ catalog) (position : Nat) (table : CatalogTable)
    (indexTable : index.table = position) (indexUnique : index.unique = true) :
    index.uniqueKey ∈ catalog.uniqueKeys position table :=
  List.mem_append_right _ (List.mem_filterMap.2 ⟨_, indexed, by simp [indexTable, indexUnique]⟩)

/-- For every catalog, object, position, table entry and key: if the key is a unique key of the
position in the catalog with the object appended ({name}`Catalog.uniqueKeys`), it is a unique
key of the position in the catalog, or the object is a unique index on the position and the key
is its key ({name}`CatalogIndex.uniqueKey`). Proof sketch: the keys of the appended catalog are
the old keys followed by the key of the object, which is present only for a unique index on the
position. -/
theorem Catalog.mem_uniqueKeys_append {catalog : Catalog} {object : CatalogObject} {position : Nat}
    {shape : CatalogTable} {key : UniqueKey} (member : key ∈ (catalog ++ [object]).uniqueKeys position shape) :
    key ∈ catalog.uniqueKeys position shape ∨ ∃ index, object.entry = .index index ∧ index.table = position ∧
      index.unique = true ∧ key = index.uniqueKey := by
  unfold Catalog.uniqueKeys at member ⊢
  rw [List.filterMap_append, ← List.append_assoc, List.mem_append] at member
  rcases member with old | new
  · exact .inl old
  · refine .inr ?_
    simp only [List.filterMap_cons, List.filterMap_nil] at new
    cases entry : object.entry with
    | table _ | view _ | trigger _ => simp [entry] at new
    | index index =>
      simp only [entry] at new
      by_cases on : index.table = position ∧ index.unique = true
      · simp only [on, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.mem_singleton] at new
        exact ⟨index, rfl, on.1, on.2, new⟩
      · have off : (index.table == position && index.unique) = false := by
          simpa [Bool.and_eq_true, beq_iff_eq] using on
        simp [off] at new

/-- For every catalog, position and table whose primary key is not empty: the primary key is in
{name}`Catalog.uniqueKeys` of the table.
Proof sketch: {name}`Catalog.uniqueKeys` starts with a primary key that is not empty. -/
theorem Catalog.primary_mem_uniqueKeys (catalog : Catalog) (position : Nat) {table : CatalogTable}
    (nonempty : table.primaryKey ≠ []) :
    UniqueKey.ofColumns table.columns table.primaryKey ∈ catalog.uniqueKeys position table := by
  unfold Catalog.uniqueKeys
  cases primary : table.primaryKey with
  | nil => exact absurd primary nonempty
  | cons _ _ => simp

/-- A write checks the unique keys of the target position and its table shape.
Proof sketch: Expand the database key lookup to its catalog lookup. -/
theorem Database.keys_eq (database : Database) (position : Nat) (table : Table) :
    database.keys position table = database.catalog.uniqueKeys position table.shape := by rfl

/-- Whether a key term reads only columns below the width: a column below the width, or an
expression that reads only such columns ({name}`Resolved.Expr.readsBelow`). -/
def KeyTerm.readsBelow (width : Nat) : KeyTerm → Bool
  | .column position => decide (position < width)
  | .expression value => value.readsBelow width

/-- Whether a unique key reads only columns below the width: each term
({name}`KeyTerm.readsBelow`), and the filter when it has one. -/
def UniqueKey.readsBelow (width : Nat) (key : UniqueKey) : Bool :=
  key.terms.all (·.term.readsBelow width) && key.filter.all (·.readsBelow width)

/-- The condition of ADD COLUMN at the position for the given database: if the position holds a
table, both hold:
* each row of the table has one cell for each column ({name}`Table.RowsWide`);
* each unique key of the position ({name}`Database.keys`) reads only columns below the width of
  the table ({name}`UniqueKey.readsBelow`).

A position without a table requires nothing. The first is an atom of {lit}`Database.Admitted`,
and the keys of a supported catalog ({name}`CatalogIndex.supported`, {name}`supportedKey`) read
only columns below the width. This file does not prove either fact.
{lit}`Database.addColumnCondition_of_admitted` (file {lit}`ValidKeyReadLaws`) proves the
condition for every admitted database. -/
def Database.AddColumnCondition (database : Database) (target : Nat) : Prop :=
  ∀ table, database.table target = some table →
    table.RowsWide ∧ ∀ key ∈ database.keys target table, key.readsBelow table.shape.columns.length = true

/-- For every catalog, position, table entry and column: if each unique key of the position for
the entry reads only columns below its width ({name}`UniqueKey.readsBelow`), the unique keys of
the position for the entry with the column appended are the same. Proof sketch: a key of the
primary key or of a UNIQUE constraint reads only its columns, which are below the width, so each
keeps its collation ({name}`UniqueKey.ofColumns`); the indexes do not read the entry. -/
theorem Catalog.uniqueKeys_appendColumn (catalog : Catalog) (position : Nat) (shape : CatalogTable)
    (column : CatalogColumn)
    (below : ∀ key ∈ catalog.uniqueKeys position shape, key.readsBelow shape.columns.length = true) :
    catalog.uniqueKeys position { shape with columns := shape.columns ++ [column] } = catalog.uniqueKeys position shape := by
  unfold Catalog.uniqueKeys at below ⊢
  congr 1
  apply List.map_congr_left
  intro positions member
  have reads := below _ (List.mem_append_left _ (List.mem_map_of_mem member))
  simp only [UniqueKey.ofColumns, UniqueKey.readsBelow, List.all_map, List.all_eq_true, Function.comp,
    KeyTerm.readsBelow, decide_eq_true_eq, Option.all_none, Bool.and_true] at reads
  simp only [UniqueKey.ofColumns, UniqueKey.mk.injEq, and_true]
  apply List.map_congr_left
  intro place inside
  rw [List.getElem?_append_left (reads place inside)]

/-- For every width and term, a direct reference must be below the width and an
expression must read only those columns. Proof sketch: inspect the term. -/
theorem KeyTerm.readsBelow_eq (width : Nat) (term : KeyTerm) :
    term.readsBelow width = match term with
      | .column position => decide (position < width)
      | .expression value => value.readsBelow width := by cases term <;> rfl

/-- For every width and key, test the terms and the optional filter separately.
Proof sketch: unfold the two tests. -/
theorem UniqueKey.readsBelow_eq (width : Nat) (key : UniqueKey) :
    key.readsBelow width =
      (key.terms.all (·.term.readsBelow width) && key.filter.all (·.readsBelow width)) := by rfl

/-- At every table satisfying the ADD COLUMN condition, stored rows have the
declared width and every current key reads within it. Proof sketch: specialize
the condition and unfold the database key lookup. -/
theorem Database.AddColumnCondition.at_table {database : Database} {target : Nat}
    (condition : database.AddColumnCondition target) {table : Table}
    (found : database.table target = some table) :
    table.RowsWide ∧ ∀ key ∈ database.catalog.uniqueKeys target table.shape,
      key.readsBelow table.shape.columns.length = true := by
  exact condition table found

/-- For every list, position and function that keeps the value of a function, the list after
{lit}`List.modify` has the same values of the function. Proof sketch: compare the elements at each
position. -/
theorem map_modify (items : List α) (position : Nat) (change : α → α) (value : α → β)
    (keeps : ∀ item, value (change item) = value item) : (items.modify position change).map value = items.map value := by
  apply List.ext_getElem?
  intro place
  simp only [List.getElem?_map, List.getElem?_modify]
  by_cases same : position = place
  · subst same; cases items[position]? <;> simp [keeps]
  · simp [same]

/-- For every list, function of a position and an element, and function on the elements whose value the first function keeps for each position, the values on {lit}`List.mapIdx` of the list are the values on the list. Proof sketch: compare the elements at each position.  -/
theorem map_mapIdx (items : List α) (change : Nat → α → α) (value : α → β)
    (keeps : ∀ place item, value (change place item) = value item) : (items.mapIdx change).map value = items.map value := by
  apply List.ext_getElem?
  intro place
  simp only [List.getElem?_map, List.getElem?_mapIdx]
  cases items[place]? <;> simp [keeps]

/-- Deferring the last foreign key preserves any projection of a column
that ignores its foreign keys. It leaves keys, alias and table options alone.
Proof sketch: Split on where the last key is stored. For a column key, the hypothesis preserves the mapped value at the modified position. -/
theorem CatalogTable.deferLast_preserves {α : Type} (table : CatalogTable) (deferred : Bool)
    (value : CatalogColumn → α) (keeps : ∀ column keys, value { column with foreignKeys := keys } = value column) :
    (table.deferLast deferred).columns.map value = table.columns.map value ∧
      (table.deferLast deferred).primaryKey = table.primaryKey ∧
      (table.deferLast deferred).uniqueKeys = table.uniqueKeys ∧ (table.deferLast deferred).rowidAlias = table.rowidAlias ∧
      (table.deferLast deferred).withoutRowid = table.withoutRowid ∧ (table.deferLast deferred).strict = table.strict := by
  unfold CatalogTable.deferLast
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨map_modify _ _ _ _ fun column => keeps column _, rfl, rfl, rfl, rfl, rfl⟩

/-- For every index and width: if {name}`CatalogIndex.supported` holds for the width, the unique key of
the index ({name}`CatalogIndex.uniqueKey`) reads only columns below the width
({name}`UniqueKey.readsBelow`). Proof sketch: the key has the terms and the filter of the index, and
the definition of support gives the same bounds as the definition of the reading. -/
theorem CatalogIndex.uniqueKey_readsBelow {index : CatalogIndex} {width : Nat}
    (supported : index.supported width = true) : index.uniqueKey.readsBelow width = true := by
  simp only [CatalogIndex.supported, Bool.and_eq_true, List.all_eq_true, List.mem_filterMap,
    decide_eq_true_eq, forall_exists_index, and_imp] at supported
  obtain ⟨⟨⟨_, positions⟩, terms⟩, filter⟩ := supported
  simp only [CatalogIndex.uniqueKey, UniqueKey.readsBelow, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun key member => ?_, filter⟩
  cases hterm : key.term with
  | column position => exact decide_eq_true (positions position key member (by rw [hterm]))
  | expression value => simpa [KeyTerm.readsBelow, hterm] using terms key member

/-- For every valid catalog, position and table at the position: each unique key of the position for
the table reads only columns below the width of the table ({name}`UniqueKey.readsBelow`). Proof sketch: a
key of the primary key or of a UNIQUE constraint names columns below the width, because the table is
supported; a key of a unique index is the key of an index that is supported for this table
({name}`CatalogIndex.uniqueKey_readsBelow`). -/
theorem Catalog.Valid.uniqueKeys_readsBelow {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    {position : Nat} {shape : CatalogTable} (present : catalog.tableAt position = some shape) :
    ∀ key ∈ catalog.uniqueKeys position shape, key.readsBelow shape.columns.length = true := by
  obtain ⟨_, _, _, _, primary, unique, _⟩ := (CatalogTable.supported_iff _ _).mp (valid.tableSupported present)
  intro key member
  unfold Catalog.uniqueKeys at member
  rcases List.mem_append.mp member with tableKey | indexKey
  · obtain ⟨positions, inside, rfl⟩ := List.mem_map.mp tableKey
    have below : ∀ place ∈ positions, place < shape.columns.length := by
      rcases List.mem_append.mp inside with first | later
      · split at first
        · cases first
        · rw [List.mem_singleton.mp first]; exact primary
      · exact (unique positions later).2
    simp only [UniqueKey.ofColumns, UniqueKey.readsBelow, List.all_map, List.all_eq_true, Function.comp,
      KeyTerm.readsBelow, decide_eq_true_eq, Option.all_none, Bool.and_true]
    exact below
  · obtain ⟨object, inside, kept⟩ := List.mem_filterMap.mp indexKey
    have supported := valid.object inside
    cases entry : object.entry with
    | table _ | view _ => simp [entry] at kept
    | trigger _ => simp [entry] at kept
    | index found =>
      simp only [entry, Bool.and_eq_true, beq_iff_eq] at kept
      split at kept <;> try contradiction
      rename_i same
      cases kept
      simp only [CatalogObject.supported, entry, Bool.and_eq_true, Bool.and_eq_true] at supported
      rw [(by simpa using same.1 : found.table = position), present] at supported
      exact CatalogIndex.uniqueKey_readsBelow (by simpa using supported.2)

/-- For every admitted database and target, the database meets {name}`Database.AddColumnCondition`: if the
target holds a table, its rows are wide and each unique key of the table reads only columns below its
width. A target without a table requires nothing. Proof sketch: {name}`Database.Admitted`
for the rows, and {name}`Catalog.Valid.uniqueKeys_readsBelow` for the keys of the valid catalog. -/
theorem Database.addColumnCondition_of_admitted {profile : Profile} {database : Database}
    (admitted : database.Admitted profile) (target : Nat) : database.AddColumnCondition target :=
  fun table present => ⟨admitted.rowsWide target table present,
    admitted.catalogSupported.uniqueKeys_readsBelow (Database.tableAt_of_table present)⟩

/-- The condition of ADD COLUMN on the width, for all three atoms: if the target holds a table,
each of its rows has one cell for each column ({name}`Table.RowsWide`). Without it the new cell
goes to the position of an old column. A target without a table requires nothing. Today it is an
atom of {lit}`Database.Admitted`, and the model does not prove that the runs keep it. -/
def Database.RowsWideAt (database : Database) (target : Nat) : Prop :=
  ∀ table, database.table target = some table → table.RowsWide

/-- The condition of ADD COLUMN for "checks hold": if the target holds a table, each CHECK
constraint of the table ({name}`CatalogTable.allChecks`) reads only columns below the width of the
table ({name}`Resolved.Expr.readsBelow`). Without it a CHECK that reads a missing column, which
reads NULL and passes, reads the new cell after ADD COLUMN. A fact of the catalog: {name}`CatalogTable.supported`
requires it of each table, so {name}`Catalog.Valid` gives it. -/
def Database.ChecksReadBelowAt (database : Database) (target : Nat) : Prop :=
  ∀ table, database.table target = some table →
    ∀ check ∈ table.shape.allChecks, check.condition.readsBelow table.shape.columns.length = true

/-- For every database whose catalog is valid and target, the database meets
{name}`Database.ChecksReadBelowAt`: if the target holds a table, each CHECK constraint of the table reads
below its width. A target without a table requires nothing. Proof sketch: a supported table has that
fact ({name}`CatalogTable.SupportedFacts`). -/
theorem Database.checksReadBelowAt_of_valid {limits : Limits} {database : Database}
    (valid : database.catalog.Valid limits) (target : Nat) : database.ChecksReadBelowAt target := by
  intro table present
  obtain ⟨_, _, _, _, _, _, _, checks⟩ := (CatalogTable.supported_iff _ _).mp
    (valid.tableSupported (Database.tableAt_of_table present))
  exact checks

/-- For every admitted database and target, the database meets {name}`Database.RowsWideAt`: if the target
holds a table, each row of the table has a cell for each column. A target without a table requires
nothing. Proof sketch: {name}`Database.Admitted` has the fact for every table. -/
theorem Database.rowsWideAt_of_admitted {profile : Profile} {database : Database}
    (admitted : database.Admitted profile) (target : Nat) : database.RowsWideAt target :=
  fun table present => admitted.rowsWide target table present

/-- The target condition applies to every matching table. Proof sketch: unfold the predicate. -/
theorem Database.RowsWideAt_iff (database : Database) (target : Nat) :
    database.RowsWideAt target ↔
    ∀ table, database.table target = some table → table.RowsWide := by rfl

/-- Each check on the selected table reads within its declared width.
Proof sketch: unfold the read bound at the given table. -/
theorem Database.ChecksReadBelowAt_iff (database : Database) (target : Nat) :
    database.ChecksReadBelowAt target ↔ ∀ table, database.table target = some table →
      ∀ check ∈ table.shape.allChecks, check.condition.readsBelow table.shape.columns.length = true := by rfl

end Belay.Sqlite.Model
