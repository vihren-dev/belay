module

public import Belay.Sqlite.Model.Query.Calm.RowReferenceLaws
public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
import Belay.Sqlite.Model.Catalog.ChildLinkLaws
import Belay.Sqlite.Model.Catalog.ForeignKeyMappingLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws
import Belay.Sqlite.Model.Query.Calm.ForeignKeySatisfiedLaws

public section

set_option doc.verso true

/-! When a supplied mapping checks exactly the same rows as the catalog's own selection. -/

namespace Belay.Sqlite.Model

/-- For every database, position and table present there, the row fact with the selected
mapping says exactly that each engine child link is satisfied by every stored row. Proof
sketch: each catalog link corresponds to one declared key, and both use the same parent. -/
theorem Table.rowReferencesHold_selected_iff (database : Database) (position : Nat) (table : Table)
    (present : database.table position = some table) :
    table.RowReferencesHold database.catalog.foreignKeyMapping database position ↔
      ∀ link ∈ childLinks database.catalog.foreignKeyLinks position, ∀ row ∈ table.rows,
        link.satisfied database row = true := by
  have shape : database.catalog.tableAt position = some table.shape := by
    rw [Database.table_eq] at present
    obtain ⟨shape, atShape, rfl⟩ := Option.map_eq_some_iff.mp present
    exact atShape
  rw [Table.RowReferencesHold_iff]
  constructor
  · intro holds link member row inRows
    obtain ⟨child, selected, found, atFound, declared⟩ :=
      (database.catalog.mem_childLinks_iff position link).mp member
    have same : found = table.shape := Option.some.inj (atFound.symm.trans shape)
    subst found
    rw [← ForeignKeyMapping.selected_satisfied database link row selected, child]
    exact holds link.key declared row inRows
  · intro holds key declared row inRows
    apply holds (database.catalog.foreignKeyMapping.link position key) ?_ row inRows
    apply (database.catalog.mem_childLinks_iff position _).mpr
    simp only [ForeignKeyMapping.link_eq, Catalog.foreignKeyMapping_parent, true_and]
    exact ⟨table.shape, shape, declared⟩

/-- For any supplied mapping compatible with a database's parent schemas, row truth
under that mapping is equivalent to row truth under the catalog-selected mapping. Empty
child tables still require schema compatibility. Proof sketch: compatibility equates each
declared parent comparison; substitute it in both directions of the row fact. -/
theorem Database.ParentSchemasCompatible.rowReferences_iff_selected {database : Database} {mapping : ForeignKeyMapping}
    (compatible : database.ParentSchemasCompatible mapping) :
    database.RowReferencesHold mapping ↔ database.RowReferencesHold database.catalog.foreignKeyMapping := by
  simp only [Database.ParentSchemasCompatible_iff, Table.ParentSchemasCompatible_iff] at compatible
  simp only [Database.RowReferencesHold_iff, Table.RowReferencesHold_iff]
  constructor <;> intro holds position table found key declared row member
  all_goals
    have same := (compatible position table found key declared).2
    simpa only [ForeignKeyMapping.link_eq, Catalog.foreignKeyMapping_parent, same] using
      holds position table found key declared row member

end Belay.Sqlite.Model
