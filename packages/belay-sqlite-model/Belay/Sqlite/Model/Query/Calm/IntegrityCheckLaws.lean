module

public import Belay.Sqlite.Model.Query.Calm.PragmaRun
public import Belay.Sqlite.Model.Query.Calm.RowChecks
import Belay.Sqlite.Model.Catalog.KeyReadLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.InProbeLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Resolution.Ddl.KeyLaws
import all Belay.Sqlite.Model.Query.Calm.PragmaRun
import all Belay.Sqlite.Model.Query.Calm.RowChecks

public section

set_option doc.verso true

/-! The laws that connect the indexes that {lit}`integrity_check` checks
({lit}`Catalog.checkedIndexes`) with the unique keys of a table ({lit}`Catalog.uniqueKeys`):
each checked index has a unique key, and each unique key is the key of a checked index or the
primary key, which has no index when it is the rowid alias or the key of a {lit}`WITHOUT ROWID`
table. -/

namespace Belay.Sqlite.Model

/-- For every catalog, position, table name and table, an index is in
{name}`Catalog.checkedIndexes` exactly when it is an index of a constraint
({name}`CatalogTable.constraintIndexes`) or of {lit}`CREATE UNIQUE INDEX`
({name}`Catalog.declaredIndexes`): the order moves indexes but adds or drops none.
Proof sketch: the two filters split the reversed list by the flag {lit}`replace`, and a reverse
keeps the members. -/
theorem Catalog.mem_checkedIndexes {catalog : Catalog} {position : Nat} {name : Identifier} {table : CatalogTable}
    {checked : CheckedIndex} :
    checked ∈ catalog.checkedIndexes position name table ↔
      checked ∈ table.constraintIndexes name ∨ checked ∈ catalog.declaredIndexes position := by
  unfold Catalog.checkedIndexes
  simp only [List.mem_append, List.mem_filter, List.mem_reverse]
  cases checked.replace <;> simp

/-- For every catalog, position and index of {name}`Catalog.declaredIndexes`: its key is the key
of a unique index on the table at the position, as {name}`Catalog.uniqueKeys` lists them.
Proof sketch: the catalog object that gives the index also gives its key. -/
theorem Catalog.key_of_declared {catalog : Catalog} {position : Nat} {checked : CheckedIndex}
    (member : checked ∈ catalog.declaredIndexes position) :
    checked.key ∈ catalog.filterMap fun object => match object.entry with
      | .index index => if index.table == position && index.unique then some index.uniqueKey else none
      | .table _ | .view _ | .trigger _ => none := by
  obtain ⟨object, inCatalog, made⟩ := List.mem_filterMap.mp member
  refine List.mem_filterMap.mpr ⟨object, inCatalog, ?_⟩
  revert made
  cases object.entry with
  | index index =>
    cases chosen : (index.table == position && index.unique) <;> simp [chosen] <;> intro made <;> subst made <;> rfl
  | table _ | view _ | trigger _ => simp

/-- For every catalog, position and key of a unique index on the table at the position, as
{name}`Catalog.uniqueKeys` lists them: an index of {name}`Catalog.declaredIndexes` has the key.
Proof sketch: the catalog object that gives the key also gives an index with it. -/
theorem Catalog.declared_of_key {catalog : Catalog} {position : Nat} {key : UniqueKey}
    (member : key ∈ catalog.filterMap fun object => match object.entry with
      | .index index => if index.table == position && index.unique then some index.uniqueKey else none
      | .table _ | .view _ | .trigger _ => none) :
    ∃ checked ∈ catalog.declaredIndexes position, checked.key = key := by
  obtain ⟨object, inCatalog, made⟩ := List.mem_filterMap.mp member
  revert made
  cases entry : object.entry with
  | index index =>
    cases chosen : (index.table == position && index.unique) <;> simp [chosen] <;> intro made <;> subst made
    exact ⟨{ name := object.name, key := index.uniqueKey, replace := false, ascendingTies := false },
      List.mem_filterMap.mpr ⟨object, inCatalog, by simp [entry, chosen]⟩, rfl⟩
  | table _ | view _ | trigger _ => simp

/-- For every catalog, position, table name, table and index of {name}`Catalog.checkedIndexes`:
the key of the index is in {name}`Catalog.uniqueKeys` of the table.
Proof sketch: an index of a constraint has a UNIQUE key or the primary key, which is not empty when
it has an index; a declared index has the key of its catalog object. -/
theorem Catalog.key_mem_uniqueKeys {catalog : Catalog} {position : Nat} {name : Identifier} {table : CatalogTable}
    {checked : CheckedIndex} (member : checked ∈ catalog.checkedIndexes position name table) :
    checked.key ∈ catalog.uniqueKeys position table := by
  rw [Catalog.uniqueKeys_eq]
  rcases Catalog.mem_checkedIndexes.mp member with constraint | declared
  · unfold CatalogTable.constraintIndexes at constraint
    obtain ⟨⟨⟨positions, replace, primary⟩, number⟩, inZip, made⟩ := List.mem_filterMap.mp constraint
    cases flag : (primary && table.withoutRowid)
    case true => simp [flag] at made
    case false =>
      simp only [flag] at made
      cases made
      refine List.mem_append_left _ (List.mem_map_of_mem ?_)
      rcases CatalogTable.of_mem_constraintKeys (List.fst_mem_of_mem_zipIdx inZip) with unique | ⟨_, isPrimary, indexed⟩
      · exact List.mem_append_right _ unique.2
      · simp only at isPrimary
        subst isPrimary
        have nonempty := CatalogTable.primaryIndexed_nonempty indexed
        simp [nonempty]
  · exact List.mem_append_right _ (Catalog.key_of_declared declared)

/-- For every table, name and entry of {name}`CatalogTable.constraintKeys` that is not the
primary key of a {lit}`WITHOUT ROWID` table: an index of
{name}`CatalogTable.constraintIndexes` has the key of the entry.
Proof sketch: the entry has a number in the {lit}`zipIdx`, and the filter keeps it. -/
theorem CatalogTable.constraintIndex_of_entry {table : CatalogTable} {name : Identifier}
    {entry : List Nat × Bool × Bool} (member : entry ∈ table.constraintKeys) (kept : (entry.2.2 && table.withoutRowid) = false) :
    ∃ checked ∈ table.constraintIndexes name, checked.key = UniqueKey.ofColumns table.columns entry.1 := by
  obtain ⟨number, found⟩ := List.mem_iff_getElem?.mp member
  have inZip : (entry, number) ∈ table.constraintKeys.zipIdx := List.mem_zipIdx_iff_getElem?.mpr found
  let made : CheckedIndex :=
    { name := autoindexName name (number + 1), key := UniqueKey.ofColumns table.columns entry.1,
      replace := entry.2.1, ascendingTies := table.withoutRowid && table.primaryKeyDescending }
  refine ⟨made, List.mem_filterMap.mpr ⟨(entry, number), inZip, ?_⟩, rfl⟩
  obtain ⟨positions, replace, primary⟩ := entry
  simp only at kept ⊢
  simp [kept, made]

/-- For every catalog, position, table name and table whose primary key has an index
({name}`CatalogTable.primaryIndexed`) and that is not a {lit}`WITHOUT ROWID` table: an index of
{name}`Catalog.checkedIndexes` has the primary key.
Proof sketch: the primary key is an entry of {name}`CatalogTable.constraintKeys`, which a table with
a rowid keeps. -/
theorem Catalog.checked_of_primary {catalog : Catalog} {position : Nat} {name : Identifier} {table : CatalogTable}
    (indexed : table.primaryIndexed = true) (rowid : table.withoutRowid = false) :
    ∃ checked ∈ catalog.checkedIndexes position name table,
      checked.key = UniqueKey.ofColumns table.columns table.primaryKey := by
  obtain ⟨_, member⟩ := CatalogTable.mem_constraintKeys_of_primary indexed
  obtain ⟨checked, found, key⟩ := CatalogTable.constraintIndex_of_entry (name := name) member (by simp [rowid])
  exact ⟨checked, Catalog.mem_checkedIndexes.mpr (.inl found), key⟩

/-- For every catalog, position, table name, table and key of {name}`Catalog.uniqueKeys`: an
index of {name}`Catalog.checkedIndexes` has the key, or the key is the primary key, which is not
empty.
Proof sketch: a key of {name}`Catalog.uniqueKeys` is the primary key, a UNIQUE key, whose entry is
not marked as the primary key, or a declared index. -/
theorem Catalog.of_mem_uniqueKeys {catalog : Catalog} {position : Nat} {name : Identifier} {table : CatalogTable}
    {key : UniqueKey} (member : key ∈ catalog.uniqueKeys position table) :
    (∃ checked ∈ catalog.checkedIndexes position name table, checked.key = key) ∨
      (table.primaryKey ≠ [] ∧ key = UniqueKey.ofColumns table.columns table.primaryKey) := by
  rw [Catalog.uniqueKeys_eq] at member
  rcases List.mem_append.mp member with ofColumns | declared
  · obtain ⟨positions, found, rfl⟩ := List.mem_map.mp ofColumns
    rcases List.mem_append.mp found with primary | unique
    · split at primary
      · simp at primary
      · simp only [List.mem_singleton] at primary
        subst primary
        exact .inr ⟨by simp_all, rfl⟩
    · obtain ⟨_, entry⟩ := CatalogTable.mem_constraintKeys_of_unique unique
      obtain ⟨checked, inConstraints, key⟩ := CatalogTable.constraintIndex_of_entry (name := name) entry (by simp)
      exact .inl ⟨checked, Catalog.mem_checkedIndexes.mpr (.inl inConstraints), key⟩
  · obtain ⟨checked, inDeclared, key⟩ := Catalog.declared_of_key declared
    exact .inl ⟨checked, Catalog.mem_checkedIndexes.mpr (.inr inDeclared), key⟩

/-! Characterize the rows and cells reported by SQLite's check pragmas (ADR 0019, D2). -/

/-- For every quick flag, table name, indexes, table and row lists {lit}`earlier` and
{lit}`rows`: the walk {name}`Table.failuresFrom` over {lit}`rows` after {lit}`earlier` gives no
failure exactly when all of these hold:

* no row of {lit}`rows` has a failure of its cells ({name}`Table.cellFailures`);
* for every row {lit}`a` of {lit}`earlier` and row {lit}`b` of {lit}`rows`: they are not out of
  order ({name}`Table.orderConflict`), and for every index of {lit}`indexes`, the entry of
  {lit}`b` is not followed by an equal entry of {lit}`a` ({name}`Table.entryDuplicated`);
* for every two rows {lit}`a` and {lit}`b` of {lit}`rows`, {lit}`a` before {lit}`b`: they are
  not out of order, and for every index of {lit}`indexes`, the entry of {lit}`a` is not followed
  by an equal entry of {lit}`b`, and the entry of {lit}`b` not by an equal entry of {lit}`a`.

Proof sketch: induction over {lit}`rows`; a row's failures are its pairs with the earlier rows
and with the later rows. -/
theorem Table.failuresFrom_eq_nil (quick : Bool) (name : Identifier) (indexes : List CheckedIndex) (table : Table) :
    ∀ earlier rows : List Row, table.failuresFrom quick name indexes earlier rows = [] ↔
      (∀ row ∈ rows, table.cellFailures name row = []) ∧
      (∀ a ∈ earlier, ∀ b ∈ rows, table.orderConflict quick a b = false ∧
        ∀ checked ∈ indexes, table.entryDuplicated quick checked b a false = false) ∧
      rows.Pairwise fun a b => table.orderConflict quick a b = false ∧ ∀ checked ∈ indexes,
        table.entryDuplicated quick checked a b true = false ∧ table.entryDuplicated quick checked b a false = false
  | earlier, [] => by simp [Table.failuresFrom]
  | earlier, row :: later => by
    have orderNil : table.orderFailures quick name earlier row = [] ↔
        ∀ a ∈ earlier, table.orderConflict quick a row = false := by
      unfold Table.orderFailures
      split <;> simp_all
    have uniqueNil : table.uniqueFailures quick indexes earlier row later = [] ↔
        ∀ checked ∈ indexes, (∀ a ∈ earlier, table.entryDuplicated quick checked row a false = false) ∧
          ∀ b ∈ later, table.entryDuplicated quick checked row b true = false := by
      simp [Table.uniqueFailures, List.filter_eq_nil_iff]
    rw [Table.failuresFrom, List.append_eq_nil_iff, List.append_eq_nil_iff, List.append_eq_nil_iff, orderNil,
      uniqueNil, Table.failuresFrom_eq_nil quick name indexes table (row :: earlier) later]
    simp only [List.mem_cons, List.pairwise_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨⟨order, cells⟩, unique⟩, laterCells, ⟨rowAll, earlierAll⟩, pairs⟩
      exact ⟨⟨cells, laterCells⟩,
        fun a member => ⟨⟨order a member, fun checked found => (unique checked found).1 a member⟩,
          earlierAll a member⟩,
        fun b member => ⟨(rowAll b member).1, fun checked found =>
          ⟨(unique checked found).2 b member, (rowAll b member).2 checked found⟩⟩, pairs⟩
    · rintro ⟨⟨cells, laterCells⟩, earlierAll, rowAll, pairs⟩
      exact ⟨⟨⟨fun a member => (earlierAll a member).1.1, cells⟩,
          fun checked found => ⟨fun a member => (earlierAll a member).1.2 checked found,
            fun b member => ((rowAll b member).2 checked found).1⟩⟩, laterCells,
        ⟨fun b member => ⟨(rowAll b member).1, fun checked found => ((rowAll b member).2 checked found).2⟩,
          fun a member => (earlierAll a member).2⟩, pairs⟩

/-- For every table name, column and cell: the cell has no failure ({name}`columnFailure`)
exactly when the cell is not NULL or the column has no NOT NULL, and the cell fits the column's
{lit}`STRICT` type when it has one.
Proof sketch: case analysis on the NOT NULL flag, the strict type and whether the cell is NULL. -/
theorem columnFailure_eq_none (name : Identifier) (column : CatalogColumn) (value : Value) :
    columnFailure name column value = none ↔
      (!column.notNull || value != .null) = true ∧ column.strictType.all (·.fits value) = true := by
  unfold columnFailure
  cases notNull : column.notNull <;> cases strict : column.strictType <;> by_cases isNull : value = .null <;>
    simp_all <;> split <;> simp_all

/-- For every table name, table and row: the row has no failure of its cells
({name}`Table.cellFailures`) exactly when, in the pairs of a column and a cell, no NOT NULL
column holds NULL, the row fits the types and it satisfies the
CHECK constraints ({name}`LiteralData.checksHold`).
Proof sketch: an append is empty when both parts are, and a {lit}`filterMap` is empty when each pair
gives none ({name}`columnFailure_eq_none`). -/
theorem Table.cellFailures_iff_checks (name : Identifier) (table : Table) (row : Row) :
    table.cellFailures name row = [] ↔
      ((table.shape.columns.zip row.values).all fun (column, value) => !column.notNull || value != .null) = true ∧
        ((table.shape.columns.zip row.values).all fun (column, value) => column.strictType.all (·.fits value)) = true ∧
        LiteralData.checksHold table.shape row = true := by
  unfold Table.cellFailures
  rw [List.append_eq_nil_iff, List.filterMap_eq_nil_iff]
  simp only [List.all_eq_true, columnFailure_eq_none]
  constructor
  · rintro ⟨cells, checks⟩
    refine ⟨fun pair member => (cells pair member).1, fun pair member => (cells pair member).2, ?_⟩
    revert checks; split <;> simp_all
  · rintro ⟨nulls, types, checks⟩
    exact ⟨fun pair member => ⟨nulls pair member, types pair member⟩, by simp [checks]⟩

/-! Compare index entries when a NOT NULL column cannot contain NULL. -/

/-- For every two values and collation, {name}`LiteralData.keyCellsEqual` does not depend on
the order of the values.
Proof sketch: the comparison is oriented ({lit}`Std.OrientedCmp.eq_swap`), so it is
{lean}`Ordering.eq` in one order exactly when in the other. -/
theorem keyCellsEqual_comm (first second : Value) (collation : Collation) :
    LiteralData.keyCellsEqual first second collation = LiteralData.keyCellsEqual second first collation := by
  unfold LiteralData.keyCellsEqual
  rw [Std.OrientedCmp.eq_swap (cmp := collation.compare) (a := first)]
  cases collation.compare second first <;> cases (first != Value.null) <;> cases (second != Value.null) <;> rfl

/-- When the first row respects NOT NULL, an index conflict requires both rows
to pass the filter and every term to have equal non-NULL cells. A NULL term
in the first row must come from a nullable term, so it rules out a conflict. -/
theorem entryConflict_eq_cells (columns : List CatalogColumn) (key : UniqueKey) (first second : Row)
    (clean : ∀ position column, columns[position]? = some column → column.notNull = true →
      LiteralData.read first position ≠ some .null) :
    entryConflict columns key first second =
      (LiteralData.keyApplies key first && LiteralData.keyApplies key second &&
        key.terms.all fun term => match LiteralData.termValue first term.term, LiteralData.termValue second term.term with
          | some a, some b => LiteralData.keyCellsEqual a b term.collation
          | _, _ => false) := by
  have notNullTerm : ∀ term : KeyTerm, termNotNull columns term = true → LiteralData.termValue first term ≠ some .null := by
    intro term marked
    cases term with
    | column position =>
      simp only [termNotNull, Option.any_eq_true] at marked
      obtain ⟨column, found, notNull⟩ := marked
      exact clean position column found notNull
    | expression _ => simp [termNotNull] at marked
  unfold entryConflict entryHasNull
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_false]
  constructor
  · rintro ⟨⟨applies, noNull⟩, cells⟩
    refine ⟨applies, fun term member => ?_⟩
    have cell := cells term member
    have clear := noNull term member
    have marked := notNullTerm term.term
    revert cell clear marked
    cases termNotNull columns term.term <;> cases LiteralData.termValue first term.term with
    | none => cases LiteralData.termValue second term.term <;> simp
    | some cellOfFirst => cases LiteralData.termValue second term.term with
      | none => simp
      | some cellOfSecond =>
        by_cases firstNull : cellOfFirst = .null <;> by_cases secondNull : cellOfSecond = .null <;>
          simp [firstNull, secondNull, entryCellsEqual, LiteralData.keyCellsEqual]
  · rintro ⟨applies, cells⟩
    have notNullFirst : ∀ term ∈ key.terms, LiteralData.termValue first term.term ≠ some .null := by
      intro term member
      have cell := cells term member
      revert cell
      cases LiteralData.termValue first term.term with
      | none => simp
      | some cellOfFirst =>
        cases LiteralData.termValue second term.term <;> by_cases firstNull : cellOfFirst = .null <;>
          simp [firstNull, LiteralData.keyCellsEqual]
    refine ⟨⟨applies, fun term member => by simp [notNullFirst term member]⟩, fun term member => ?_⟩
    have cell := cells term member
    have notNull := notNullFirst term member
    revert cell notNull
    cases LiteralData.termValue first term.term with
    | none => simp
    | some cellOfFirst => cases LiteralData.termValue second term.term with
      | none => simp
      | some cellOfSecond =>
        by_cases firstNull : cellOfFirst = .null <;> by_cases secondNull : cellOfSecond = .null <;>
          simp [firstNull, secondNull, entryCellsEqual, LiteralData.keyCellsEqual]

/-- For every table with {name}`Table.NotNull` and every row of it: at each position with a NOT
NULL column, the cell of the row, if any, is not NULL.
Proof sketch: it is {name}`Table.NotNull` at the row with the NULL cell. -/
theorem Table.NotNull.clean {table : Table} (notNull : table.NotNull) {row : Row} (member : row ∈ table.rows) :
    ∀ position column, table.shape.columns[position]? = some column → column.notNull = true →
      LiteralData.read row position ≠ some .null :=
  fun position column found marked cell =>
    (Table.NotNull_iff_forall _).mp notNull row member position column .null found cell marked rfl

/-- For every table, index and two rows: the entry of the second row comes after the entry of
the first row when the second is later in the scan, or the entry of the first row comes after
the entry of the second row when the first is earlier in the scan ({name}`Table.entryFollows`).
Proof sketch: the comparison of the primary keys is oriented ({name}`Resolved.compareSort_transCmp`), so
when the second key is less than the first, the first is greater than the second. -/
theorem Table.entryFollows_total (table : Table) (checked : CheckedIndex) (first second : Row) :
    table.entryFollows checked first second true = true ∨ table.entryFollows checked second first false = true := by
  have swap : table.ascendingKeyOrder second first = (table.ascendingKeyOrder first second).swap := by
    unfold Table.ascendingKeyOrder
    have := Resolved.compareSort_transCmp (table.shape.primaryKey.map fun position =>
      (false, (table.shape.columns[position]?.map (·.collation)).getD .binary))
    exact Std.OrientedCmp.eq_swap
  unfold Table.entryFollows
  rw [swap]
  cases checked.ascendingTies <;> cases table.ascendingKeyOrder first second <;> simp [Ordering.swap]

/-- The order check compares only a WITHOUT ROWID primary key in a full
check. An empty key or a NULL first term skips the comparison.
Proof sketch: Expand the ordering test to expose its guard and row comparison. -/
theorem Table.orderConflict_eq (table : Table) (quick : Bool) (first second : Row) :
    table.orderConflict quick first second =
      let key := UniqueKey.ofColumns table.shape.columns table.shape.primaryKey
      !quick && table.shape.withoutRowid &&
        !(match key.terms with
          | [] => true
          | term :: _ => LiteralData.termValue second term.term == some .null) &&
        entryConflict table.shape.columns key first second := by rfl

/-- An index reports duplicates only in a full check, when the other
entry follows this one and the keys conflict. -/
theorem Table.entryDuplicated_eq (table : Table) (quick : Bool) (index : CheckedIndex)
    (first second : Row) (later : Bool) :
    table.entryDuplicated quick index first second later =
      (table.entryFollows index first second later &&
        (!quick && entryConflict table.shape.columns index.key first second)) := by rfl

end Belay.Sqlite.Model
