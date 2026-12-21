module

public import Belay.Sqlite.Model.Catalog.TableMutationLaws
public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Query.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropShapeLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.ContextLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropKeyLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-! The rows of a table that lost a column (ADR 0019, D4): the facts about the stored rows that hold again
after ALTER TABLE DROP COLUMN. A cell at a position of the shorter row is the cell at the position of the
longer row that {lit}`dropSource` names, and a column at a position of the shorter table is the column at
that position, changed in its constraints only. -/

namespace Belay.Sqlite.Model

/-- The position of the longer list that a position of the list without the item at the index names: a
position before the index is the same, and a position from the index on is one higher. -/
def dropSource (index position : Nat) : Nat := if position < index then position else position + 1

/-- For every index and position other than it: {name}`dropSource` undoes {lit}`dropPosition`. Proof sketch: a
case split on the position against the index. -/
theorem dropSource_dropPosition {index position : Nat} (other : position ≠ index) :
    dropSource index (dropPosition index position) = position := by
  by_cases before : position < index
  · simp [dropSource, dropPosition_eq, before]
  · have after : ¬(position - 1 < index) := by omega
    simp only [dropSource, dropPosition_eq, before, after, ↓reduceIte]
    omega

/-- For every list, index and position: the item at the position of the list without the item at the index is
the item at {name}`dropSource` of the list. Proof sketch: {lit}`List.getElem?_eraseIdx`. -/
theorem getElem?_eraseIdx_source {α : Type} (items : List α) (index position : Nat) :
    (items.eraseIdx index)[position]? = items[dropSource index position]? := by
  by_cases before : position < index <;> simp [dropSource, before, List.getElem?_eraseIdx]

/-- The table after DROP COLUMN: the shape without the column ({name}`CatalogTable.dropColumnAt`) and each row
without the cell of the column ({name}`Row.dropValue`). -/
def Table.dropColumn (index : Nat) (table : Table) : Table :=
  { shape := table.shape.dropColumnAt index, rows := table.rows.map (Row.dropValue index) }

/-- For every table, index and position: the column at the position of the table after the drop is the column at
{name}`dropSource`, changed by the drop. Proof sketch: {name}`getElem?_eraseIdx_source`. -/
theorem Table.dropColumn_column (table : Table) (index position : Nat) :
    (table.dropColumn index).shape.columns[position]? =
      (table.shape.columns[dropSource index position]?).map (·.dropColumn index) := by
  simp [Table.dropColumn, CatalogTable.columns_dropColumnAt, List.getElem?_map, getElem?_eraseIdx_source]

/-- For every row, index and position: the cell at the position of the row without the cell at the index is the
cell at {name}`dropSource`. Proof sketch: {name}`getElem?_eraseIdx_source`. -/
theorem Row.dropValue_cell (row : Row) (index position : Nat) :
    (row.dropValue index).values[position]? = row.values[dropSource index position]? :=
  getElem?_eraseIdx_source row.values index position

/-- For every table, index and its rows: the rowids of the table after the drop are those before it, so a table
without two rows of one rowid keeps that. Proof sketch: the drop keeps the rowid of each row. -/
theorem Table.RowidsDistinct.dropColumn {table : Table} (distinct : table.RowidsDistinct) (index : Nat) :
    (table.dropColumn index).RowidsDistinct := by
  have same : Row.rowid ∘ Row.dropValue index = Row.rowid := rfl
  simpa [Table.rowidsDistinct_iff_nodup, Table.dropColumn, List.map_map, same] using distinct

/-- For every table with rowids in the range and every index: the table after the drop has them. Proof sketch:
the drop keeps the rowid of each row. -/
theorem Table.RowidsInRange.dropColumn {table : Table} (inRange : table.RowidsInRange) (index : Nat) :
    (table.dropColumn index).RowidsInRange := by
  rw [Table.rowidsInRange_iff_forall] at inRange ⊢
  intro row member
  obtain ⟨original, inRows, same⟩ := List.mem_map.mp member
  subst same
  exact inRange original inRows

/-- For every table with {name}`Table.RowsWide` and an index inside its columns: the table after the drop has it.
Proof sketch: a row and the columns each lose one place ({lit}`List.length_eraseIdx_of_lt`). -/
theorem Table.RowsWide.dropColumn {table : Table} (wide : table.RowsWide) {index : Nat}
    (inside : index < table.shape.columns.length) : (table.dropColumn index).RowsWide := by
  rw [Table.rowsWide_iff_forall] at wide ⊢
  intro row member
  obtain ⟨original, inRows, same⟩ := List.mem_map.mp member
  subst same
  have := wide original inRows
  simp [Table.dropColumn, Row.dropValue, CatalogTable.columns_dropColumnAt, List.length_eraseIdx_of_lt (this ▸ inside),
    List.length_eraseIdx_of_lt inside, this]

/-! The facts about the cells of a table that hold again after ALTER TABLE DROP COLUMN (ADR 0019, D4): the
stored form of the cells, the rowid alias, NOT NULL, the STRICT types and the CHECK constraints. Each cell and
each column of the table after the drop is a cell and a column of the table before it
({lit}`Table.dropColumn_column`, {lit}`Row.dropValue_cell`), and a CHECK constraint that stays reads no
dropped cell ({lit}`Resolved.Expr.eval_dropColumn`). -/

/-- For every table with {name}`Table.RowsStored` and every index: the table after the drop has it. Proof
sketch: a cell and a column of the table after the drop are those of the table before it at the position
{name}`dropSource`; the drop keeps the affinity of a column. -/
theorem Table.RowsStored.dropColumn {table : Table} (stored : table.RowsStored) (index : Nat) :
    (table.dropColumn index).RowsStored := by
  rw [Table.RowsStored_iff_forall] at stored ⊢
  intro row member
  rw [Row.Stored_iff]
  intro position column value found cell
  obtain ⟨original, inRows, same⟩ := List.mem_map.mp member
  subst same
  rw [Table.dropColumn_column] at found
  rw [Row.dropValue_cell] at cell
  obtain ⟨before, foundBefore, rfl⟩ := Option.map_eq_some_iff.mp found
  rw [CatalogColumn.affinity_dropColumn]
  exact (Row.Stored_iff _ _).mp (stored original inRows) _ before value foundBefore cell

/-- For every table with {name}`Table.RowsAliased` and an index that is not the rowid alias: the table after the
drop has it. Proof sketch: the alias moves with {lit}`dropPosition`, and the cell at the moved position is the cell
at the alias ({name}`Row.dropValue_cell`). -/
theorem Table.RowsAliased.dropColumn {table : Table} (aliased : table.RowsAliased) {index : Nat}
    (notAlias : table.shape.rowidAlias ≠ some index) : (table.dropColumn index).RowsAliased := by
  rw [Table.RowsAliased_iff_forall] at aliased ⊢
  intro row member
  rw [Row.Aliased_iff, Table.dropColumn, CatalogTable.rowidAlias_dropColumnAt]
  intro position same
  obtain ⟨original, inRows, rfl⟩ := List.mem_map.mp member
  obtain ⟨alias, isAlias, rfl⟩ := Option.map_eq_some_iff.mp (show (table.shape.rowidAlias.map (dropPosition index)) = some position from same)
  have different : alias ≠ index := fun h => notAlias (h ▸ isAlias)
  rw [Row.dropValue_cell]
  have : dropSource index (dropPosition index alias) = alias := dropSource_dropPosition different
  rw [this]
  exact (Row.Aliased_iff _ _).mp (aliased original inRows) alias isAlias

/-- For every table with {name}`Table.NotNull` and every index: the table after the drop has it. Proof sketch: a
cell and a column of the table after the drop are those of the table before it at {name}`dropSource`; the drop
keeps the NOT NULL flag of a column. -/
theorem Table.NotNull.dropColumn {table : Table} (notNull : table.NotNull) (index : Nat) :
    (table.dropColumn index).NotNull := by
  rw [Table.NotNull_iff_forall] at notNull ⊢
  intro row member position column value found cell flagged
  obtain ⟨original, inRows, rfl⟩ := List.mem_map.mp member
  rw [Table.dropColumn_column] at found
  rw [Row.dropValue_cell] at cell
  obtain ⟨before, foundBefore, rfl⟩ := Option.map_eq_some_iff.mp found
  rw [CatalogColumn.notNull_dropColumn] at flagged
  exact notNull original inRows _ before value foundBefore cell flagged

/-- For every table with {name}`Table.TypesFit` and every index: the table after the drop has it. Proof sketch: as
{name}`Table.NotNull.dropColumn`; the drop keeps the STRICT type of a column. -/
theorem Table.TypesFit.dropColumn {table : Table} (fits : table.TypesFit) (index : Nat) :
    (table.dropColumn index).TypesFit := by
  rw [Table.TypesFit_iff_forall] at fits ⊢
  intro row member position column value found cell
  obtain ⟨original, inRows, rfl⟩ := List.mem_map.mp member
  rw [Table.dropColumn_column] at found
  rw [Row.dropValue_cell] at cell
  obtain ⟨before, foundBefore, rfl⟩ := Option.map_eq_some_iff.mp found
  rw [CatalogColumn.strictType_dropColumn]
  exact fits original inRows _ before value foundBefore cell

/-- For every row, index and CHECK constraint that does not read the column at the index: the constraint after the
drop holds on the row without the cell exactly when the constraint holds on the row. Proof sketch: the two
conditions have one value ({lit}`Resolved.Expr.eval_dropColumn`). -/
theorem LiteralData.checkHolds_dropValue (row : Row) (index : Nat) {check : CheckConstraint}
    (free : check.condition.readsColumn index = false) :
    LiteralData.checkHolds (row.dropValue index) (check.dropColumn index) = LiteralData.checkHolds row check := by
  simp only [LiteralData.checkHolds_eq, CheckConstraint.condition_dropColumn, Row.dropValue]
  rw [Resolved.Expr.eval_dropColumn _ (Resolved.EvalContext.plain_rowFree 0) index row.values free]

/-- For every table with {name}`Table.ChecksHold` and an index that the table can lose
({name}`CatalogTable.DropsCleanly`): the table after the drop has it. Proof sketch: a CHECK constraint of the table
after the drop is a constraint that stays, changed by the drop ({name}`CatalogTable.allChecks_dropColumnAt`); it reads
no dropped cell, so it holds on the row without the cell as the constraint holds on the row
({name}`LiteralData.checkHolds_dropValue`). -/
theorem Table.ChecksHold.dropColumn {table : Table} (holds : table.ChecksHold) {index : Nat}
    (clean : table.shape.DropsCleanly index) : (table.dropColumn index).ChecksHold := by
  intro row member check inChecks
  obtain ⟨original, inRows, rfl⟩ := List.mem_map.mp member
  have inChecks : check ∈ (table.shape.checksAfterDrop index).map (CheckConstraint.dropColumn index) := by
    simpa [Table.dropColumn, CatalogTable.allChecks_dropColumnAt] using inChecks
  obtain ⟨stays, inStays, rfl⟩ := List.mem_map.mp inChecks
  rw [LiteralData.checkHolds_dropValue original index (clean.checks stays inStays)]
  exact holds original inRows stays (CatalogTable.mem_allChecks_of_checksAfterDrop inStays)

/-! Shared table frame evidence and database update facts, below invariant instances. -/

/-- The shared frame contract of a table property. For each table, the following facts hold:
* a table without rows has it (CREATE TABLE stores such a table);
* a table with the same catalog entry as a table that has it, and a sublist of its rows, has it
  (DELETE stores such a table);
* a table with the same rows as a table that has it, and a shape that differs only in names
  ({lit}`CatalogTable.blankNames`), has it (a rename stores such a table);
* a table that has it and can lose a column cleanly still has it without the column (DROP COLUMN stores such a table).

Use {lit}`Table.rowidsDistinctAtom` for distinct rowids. Row-local constraint evidence extends this contract. -/
structure TableAtom (atom : Table → Prop) : Prop where
  /-- A table without rows has the property. -/
  empty : ∀ table, table.rows = [] → atom table
  /-- A table with the same entry and a sublist of the rows of a table that has the property has
  it. -/
  sublist : ∀ table other, atom table → other.shape = table.shape → other.rows.Sublist table.rows → atom other
  /-- A table with the same rows and a shape with the same names blanked
  ({lit}`CatalogTable.blankNames`) as a table that has the property has it. -/
  renamed : ∀ table other, atom table → other.rows = table.rows →
    table.shape.blankNames = other.shape.blankNames → atom other
  /-- A table that can lose a column ({lit}`CatalogTable.DropsCleanly`) and has the property still has it after
  the drop ({lit}`Table.dropColumn`): a DROP COLUMN stores such a table. -/
  dropped : ∀ table index, atom table → table.shape.DropsCleanly index → atom (table.dropColumn index)

/-- For every atom, database and object whose row lists match its catalog: if the atom is a
{name}`TableAtom` and every table of the database has it, every table of the database with the
object and an empty row list appended has it. Proof sketch: a table of the new database is a table
of the old one or has no rows ({name}`Database.table_append_cases`). -/
theorem Database.EachTable.appendEmpty {atom : Table → Prop} (tableAtom : TableAtom atom) {database : Database}
    (every : database.EachTable atom) (aligned : database.rows.length = database.catalog.length)
    (object : CatalogObject) :
    ({ catalog := database.catalog ++ [object], rows := database.rows ++ [[]] } : Database).EachTable atom := by
  apply (Database.EveryTable_iff _ _).mpr
  intro position table present
  rcases Database.table_append_cases aligned object present with old | empty
  · exact (Database.EveryTable_iff _ _).mp every position table old
  · exact tableAtom.empty table empty

/-! The unique keys of a table that lost a column (ADR 0019, D4): two rows without the cell conflict on a key
that does not read the column, changed by the drop, exactly when the rows conflict on the key. So a table whose
rows hold the keys keeps them. -/

/-- For every row, index and key term that does not read the column at the index: the value of the term after the
drop, over the row without the cell, is the value of the term over the row. Proof sketch: a column term reads the
cell that {name}`Row.dropValue_cell` finds at the moved position, and an expression term has one value
({lit}`Resolved.Expr.eval_dropColumn`). -/
theorem LiteralData.termValue_dropValue (row : Row) (index : Nat) {term : KeyTerm} (free : term.readsColumn index = false) :
    LiteralData.termValue (row.dropValue index) (term.dropColumn index) = LiteralData.termValue row term := by
  cases term with
  | column position =>
    have other : position ≠ index := by simpa [KeyTerm.readsColumn_eq] using free
    simp [LiteralData.termValue_eq, KeyTerm.dropColumn_eq, Row.dropValue_cell, dropSource_dropPosition other]
  | expression value =>
    have free : value.readsColumn index = false := by simpa [KeyTerm.readsColumn_eq] using free
    simp [LiteralData.termValue_eq, KeyTerm.dropColumn_eq, Row.dropValue,
      Resolved.Expr.eval_dropColumn _ (Resolved.EvalContext.plain_rowFree 0) index row.values free]

/-- For every row, index and key that does not read the column at the index: the key after the drop applies to the
row without the cell exactly when the key applies to the row. Proof sketch: the filter has one value
({lit}`Resolved.Expr.eval_dropColumn`). -/
theorem LiteralData.keyApplies_dropValue (row : Row) (index : Nat) {key : UniqueKey} (free : key.readsColumn index = false) :
    LiteralData.keyApplies (key.dropColumn index) (row.dropValue index) = LiteralData.keyApplies key row := by
  rw [LiteralData.keyApplies_eq, LiteralData.keyApplies_eq, UniqueKey.dropColumn_eq]
  dsimp only
  cases hfilter : key.filter with
  | none => rfl
  | some filter =>
    have free : filter.readsColumn index = false := by
      have both := free
      simp only [UniqueKey.readsColumn_eq, hfilter, Option.map_some, Option.getD_some, Bool.or_eq_false_iff] at both
      exact both.2
    simp [Row.dropValue, Resolved.Expr.eval_dropColumn _ (Resolved.EvalContext.plain_rowFree 0) index row.values free]

/-- For every rows, index and key that does not read the column at the index: two rows without the cell conflict
on the key after the drop exactly when the rows conflict on the key. Proof sketch: the key applies to a row, and each
term has a value, as before ({name}`LiteralData.keyApplies_dropValue`, {name}`LiteralData.termValue_dropValue`). -/
theorem LiteralData.keyEqual_dropValue (first second : Row) (index : Nat) {key : UniqueKey} (free : key.readsColumn index = false) :
    LiteralData.keyEqual (key.dropColumn index) (first.dropValue index) (second.dropValue index) =
      LiteralData.keyEqual key first second := by
  have terms : ∀ term ∈ key.terms, term.term.readsColumn index = false := by
    intro term member
    have := free
    simp only [UniqueKey.readsColumn_eq, Bool.or_eq_false_iff, List.any_eq_false] at this
    exact Bool.eq_false_iff.mpr fun h => this.1 term member h
  unfold LiteralData.keyEqual
  rw [LiteralData.keyApplies_dropValue first index free, LiteralData.keyApplies_dropValue second index free]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [UniqueKey.dropColumn_eq, List.all_map, List.all_eq_true, Function.comp]
  refine forall_congr' fun term => imp_congr_right fun member => ?_
  simp only [IndexKey.dropColumn_eq, LiteralData.termValue_dropValue first index (terms term member),
    LiteralData.termValue_dropValue second index (terms term member)]

/-- For every table with {name}`Table.KeysUnique` for some keys, every index, and keys that do not read the column at
the index: the table after the drop has {name}`Table.KeysUnique` for the keys changed by the drop. Proof sketch: the
rows after the drop are the rows without the cell, and two of them conflict on a key after the drop exactly when the
rows conflict on the key ({name}`LiteralData.keyEqual_dropValue`). -/
theorem Table.KeysUnique.dropColumn {keys : List UniqueKey} {table : Table} (unique : table.KeysUnique keys) (index : Nat)
    (free : ∀ key ∈ keys, key.readsColumn index = false) :
    (table.dropColumn index).KeysUnique (keys.map (UniqueKey.dropColumn index)) := by
  intro changed member
  obtain ⟨key, inKeys, rfl⟩ := List.mem_map.mp member
  simp only [Table.dropColumn, List.pairwise_map]
  exact (unique key inKeys).imp fun {first second} same => by
    rw [LiteralData.keyEqual_dropValue first second index (free key inKeys)]
    exact same

end Belay.Sqlite.Model
