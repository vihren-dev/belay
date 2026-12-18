module

public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Ddl.ColumnChanges
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import all Belay.Sqlite.Model.Resolution.Ddl.ColumnChanges

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every table: the CHECK constraints of the table after the drop are those that stay
({name}`CatalogTable.checksAfterDrop`), changed by the drop. Proof sketch: the columns without the dropped column,
changed, give the changed CHECK constraints of their columns in order. -/
theorem CatalogTable.allChecks_dropColumnAt (table : CatalogTable) (index : Nat) :
    (table.dropColumnAt index).allChecks = (table.checksAfterDrop index).map (CheckConstraint.dropColumn index) := by
  simp [CatalogTable.allChecks_eq, CatalogTable.dropColumnAt, CatalogTable.checksAfterDrop, List.flatMap_map,
    CatalogColumn.dropColumn, List.map_append, List.map_flatMap]

/-- For every table: a CHECK constraint that stays when the column at the index is dropped is a CHECK
constraint of the table. Proof sketch: the column of the constraint is a column of the table
({lit}`List.mem_of_mem_eraseIdx`). -/
theorem CatalogTable.mem_allChecks_of_checksAfterDrop {table : CatalogTable} {index : Nat} {check : CheckConstraint}
    (stays : check ∈ table.checksAfterDrop index) : check ∈ table.allChecks := by
  unfold CatalogTable.checksAfterDrop at stays
  rw [CatalogTable.allChecks_eq]
  rcases List.mem_append.mp stays with inColumns | inTable
  · obtain ⟨column, inColumn, inChecks⟩ := List.mem_flatMap.mp inColumns
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨column, List.mem_of_mem_eraseIdx inColumn, inChecks⟩)
  · exact List.mem_append_right _ inTable

/-- For every table and index, the drop adjusts the rowid alias with the other positions.
Proof sketch: unfold the table update. -/
theorem CatalogTable.rowidAlias_dropColumnAt (table : CatalogTable) (index : Nat) :
    (table.dropColumnAt index).rowidAlias = table.rowidAlias.map (dropPosition index) := by rfl

/-- After any column drop, the condition of a CHECK constraint is its original condition
with adjusted column positions. Proof sketch: unfold the constraint update. -/
theorem CheckConstraint.condition_dropColumn (check : CheckConstraint) (index : Nat) :
    (check.dropColumn index).condition = check.condition.dropColumn index := by rfl

/-- For every column and index, the drop preserves the column's affinity.
Proof sketch: unfold the column update. -/
theorem CatalogColumn.affinity_dropColumn (column : CatalogColumn) (index : Nat) :
    (column.dropColumn index).affinity = column.affinity := by
  rw [CatalogColumn.affinity_eq, CatalogColumn.affinity_eq]
  rfl

/-- For every column and index, the drop preserves the column's NOT NULL flag.
Proof sketch: unfold the column update. -/
theorem CatalogColumn.notNull_dropColumn (column : CatalogColumn) (index : Nat) :
    (column.dropColumn index).notNull = column.notNull := by rfl

/-- For every column and index, the drop preserves the column's strict type.
Proof sketch: unfold the column update. -/
theorem CatalogColumn.strictType_dropColumn (column : CatalogColumn) (index : Nat) :
    (column.dropColumn index).strictType = column.strictType := by rfl

/-! Dropping a column requires every surviving constraint to be independent of that column. -/

/-- The facts that a table gives when the column at the index can leave it: the index is inside the
columns, and no key, rowid alias, CHECK constraint that stays, generated expression that stays or foreign key
that stays names the column. -/
structure CatalogTable.DropsCleanly (index : Nat) (table : CatalogTable) : Prop where
  /-- The index is the position of a column. -/
  inside : index < table.columns.length
  /-- The primary key does not name the column. -/
  primary : ∀ position ∈ table.primaryKey, position ≠ index
  /-- No UNIQUE key names the column. -/
  keys : ∀ key ∈ table.uniqueKeys, ∀ position ∈ key, position ≠ index
  /-- The column is not the rowid alias. -/
  alias : table.rowidAlias ≠ some index
  /-- No CHECK constraint that stays reads the column. -/
  checks : ∀ check ∈ table.checksAfterDrop index, check.condition.readsColumn index = false
  /-- No generated expression of another column reads the column. -/
  generated : ∀ column ∈ table.columns.eraseIdx index, ∀ how, column.generated = some how →
    how.expression.readsColumn index = false
  /-- No foreign key that stays names the column. -/
  foreign : ∀ column ∈ table.columns.eraseIdx index, ∀ key ∈ column.foreignKeys, index ∉ key.columns
  /-- No foreign key of the table constraints names the column. -/
  tableForeign : ∀ key ∈ table.foreignKeys, index ∉ key.columns

/-- For every table that passes {name}`CatalogTable.droppable`, the facts of
{name}`CatalogTable.DropsCleanly` hold. Proof sketch: unfold the Boolean tests into membership facts. -/
theorem CatalogTable.droppable_spec {index : Nat} {table : CatalogTable} (ok : table.droppable index = true) :
    table.DropsCleanly index := by
  simp [CatalogTable.droppable, CatalogTable.independentOf] at ok
  obtain ⟨⟨⟨⟨⟨inside, _⟩, primary⟩, alias⟩, keys⟩, ⟨⟨columns, ownChecks⟩, foreign⟩⟩ := ok
  refine ⟨inside, fun position member same => primary (same ▸ member),
    fun key member position inKey same => keys key member (same ▸ inKey), alias, ?_, ?_, ?_, foreign⟩
  · intro check member
    rcases List.mem_append.mp member with inColumns | inTable
    · obtain ⟨column, inColumn, inChecks⟩ := List.mem_flatMap.mp inColumns
      exact (columns column inColumn).1.1 check inChecks
    · exact ownChecks check inTable
  · intro column member how generated
    have := (columns column member).1.2
    simpa [generated] using this
  · intro column member key inKey
    exact (columns column member).2 key inKey

/-! The tables of the catalog after ALTER TABLE DROP COLUMN (ADR 0019, D4): the table at the position has
lost the column, and every other table is as it was. -/

/-- For every catalog, position, index and slot: the object of the catalog after the drop at the slot is the
object before it, changed by {lit}`CatalogObject.dropColumn`. Proof sketch: {lit}`List.getElem?_mapIdx`. -/
theorem Catalog.dropColumn_getElem? (catalog : Catalog) (position index slot : Nat) :
    (catalog.dropColumn position index)[slot]? =
      catalog[slot]?.map (CatalogObject.dropColumn position index slot) := by
  simp [Catalog.dropColumn, List.getElem?_mapIdx]

/-- For every catalog, position and index: the catalog after the drop has as many objects as before. Proof
sketch: {lit}`List.length_mapIdx`. -/
theorem Catalog.length_dropColumn (catalog : Catalog) (position index : Nat) :
    (catalog.dropColumn position index).length = catalog.length := by
  simp [Catalog.dropColumn]

/-- For every catalog, position, index and table: if the catalog has the table at the position, the catalog
after the drop has the table without the column at the position. Proof sketch:
{name}`Catalog.dropColumn_getElem?` and the entry of the object. -/
theorem Catalog.tableAt_dropColumn_same {catalog : Catalog} {position index : Nat} {table : CatalogTable}
    (found : catalog.tableAt position = some table) :
    (catalog.dropColumn position index).tableAt position = some (table.dropColumnAt index) := by
  rw [Catalog.tableAt_eq] at found ⊢
  rw [Catalog.dropColumn_getElem?]
  rcases hold : catalog[position]? with _ | ⟨name, entry⟩
  · simp [hold] at found
  · cases entry <;> simp_all [CatalogObject.dropColumn]

/-- For every catalog, two different positions, and index: the table of the catalog after the drop at the
other position is the table of the catalog before it. Proof sketch: {name}`Catalog.dropColumn_getElem?`;
an index at the position stays an index, and the other objects stay. -/
theorem Catalog.tableAt_dropColumn_other (catalog : Catalog) {position other : Nat} (index : Nat)
    (different : other ≠ position) :
    (catalog.dropColumn position index).tableAt other = catalog.tableAt other := by
  rw [Catalog.tableAt_eq, Catalog.tableAt_eq]
  rw [Catalog.dropColumn_getElem?]
  rcases hold : catalog[other]? with _ | ⟨name, entry⟩
  · simp
  · cases entry <;> simp_all [CatalogObject.dropColumn]

/-- For every catalog, position and index that pass {name}`Catalog.droppable`: the catalog has a table at the
position, and that table gives the facts of {name}`CatalogTable.DropsCleanly`; no index of the catalog reads the
column. Proof sketch: unfold the test, and use {name}`CatalogTable.droppable_spec`. -/
theorem Catalog.droppable_spec {catalog : Catalog} {position index : Nat} (ok : catalog.droppable position index = true) :
    ∃ table, catalog.tableAt position = some table ∧ table.DropsCleanly index ∧
      ∀ object ∈ catalog, ∀ definition, object.entry = .index definition →
        definition.readsColumn position index = false := by
  unfold Catalog.droppable at ok
  rcases hold : catalog[position]? with _ | ⟨name, entry⟩
  · simp [hold] at ok
  · cases entry with
    | table table =>
      simp only [hold, Bool.and_eq_true] at ok
      refine ⟨table, by simp [Catalog.tableAt_eq, hold], CatalogTable.droppable_spec ok.1, ?_⟩
      intro object member definition same
      have := List.all_eq_true.mp ok.2 object member
      simpa [CatalogObject.allowsDrop, same] using this
    | index _ | view _ | trigger _ => simp [hold] at ok

end Belay.Sqlite.Model
