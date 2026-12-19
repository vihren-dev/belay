module

public import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropTable
public import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropSpec
import all Belay.Sqlite.Model.Resolution.Ddl.ColumnDropTable
import all Belay.Sqlite.Model.Resolution.Ddl.ColumnDropSpec
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws

public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep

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

end Belay.Sqlite.Model
