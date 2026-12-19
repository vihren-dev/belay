module

public import Belay.Sqlite.Model.Query.Calm.RowReferenceLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Catalog.TableChangesLaws
import Belay.Sqlite.Model.Catalog.ForeignKeyMappingLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws

public section

set_option doc.verso true

/-! CREATE appends an empty object. Row comparisons stay fixed; new declarations and
changed parent selection have separate schema obligations. -/
namespace Belay.Sqlite.Model

/-- For every aligned database, appended object and position, appending the object with
an empty row list preserves the visible rows at that position. A new table has no rows.
Proof sketch: an old table stays identical; every other resulting table is empty. -/
theorem Database.rowsAt_appendEmpty (database : Database)
    (aligned : database.rows.length = database.catalog.length) (object : CatalogObject) (position : Nat) :
    ({catalog := database.catalog ++ [object], rows := database.rows ++ [[]]} : Database).rowsAt position =
      database.rowsAt position := by
  cases old : database.table position with
  | some table =>
    have kept := database.table_append object old
    simp only [Database.rowsAt_eq, old, kept]
  | none =>
    cases fresh : ({catalog := database.catalog ++ [object], rows := database.rows ++ [[]]} : Database).table position with
    | none => simp only [Database.rowsAt_eq, old, fresh]
    | some table =>
      rcases Database.table_append_cases aligned object fresh with found | empty
      · rw [old] at found; cases found
      · simp only [Database.rowsAt_eq, old, fresh, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, empty]

/-- For every aligned database, object, supplied link and child row, appending the object
with empty storage leaves the supplied comparison unchanged. This includes links to absent
positions: a newly created parent table is empty too. Supporting indexes and the catalog's
choice of a new link are irrelevant. Proof sketch: preserve existing parent tables and rows;
when the old parent is absent, any new parent has no rows, so both tests use only NULL cells. -/
theorem ForeignKeyLink.satisfied_appendEmpty (database : Database)
    (aligned : database.rows.length = database.catalog.length) (object : CatalogObject)
    (link : ForeignKeyLink) (row : Row) :
    link.satisfied {catalog := database.catalog ++ [object], rows := database.rows ++ [[]]} row =
      link.satisfied database row := by
  cases selected : link.parent with
  | missing | mismatch => simp only [ForeignKeyLink.satisfied_eq, selected]
  | located position comparison =>
    have rows := database.rowsAt_appendEmpty aligned object position
    cases shape : database.catalog.tableAt position with
    | some shape =>
      have kept := Catalog.tableAt_append object shape
      simp only [ForeignKeyLink.satisfied_eq, selected, shape, kept, rows]
    | none =>
      have empty : database.rowsAt position = [] := by simp only [Database.rowsAt_eq, Database.table_eq, shape, Option.map_none, Option.getD_none]
      cases fresh : (database.catalog ++ [object]).tableAt position <;>
        simp only [ForeignKeyLink.satisfied_eq, selected, shape, fresh, rows, empty, parentFound_eq, List.any_nil, Bool.or_false]
      all_goals cases comparison <;> simp_all only [Option.any_none, Bool.or_false]
      all_goals split <;> exact Bool.or_false _

/-- For any aligned database with row references under a supplied mapping, appending an
object with no rows preserves row references under a new mapping that agrees on every old
declaration. New declarations need no row premise because the new table is empty. Parent-key
selection may change. Proof sketch: old child rows use the unchanged supplied comparison;
new tables have no child rows to check. -/
theorem Database.RowReferencesHold.appendEmpty {database : Database} {mapping nextMapping : ForeignKeyMapping}
    (holds : database.RowReferencesHold mapping) (aligned : database.rows.length = database.catalog.length)
    (object : CatalogObject)
    (same : ∀ position table, database.table position = some table → ∀ key ∈ table.shape.allForeignKeys,
      nextMapping.parent position key = mapping.parent position key) :
    ({catalog := database.catalog ++ [object], rows := database.rows ++ [[]]} : Database).RowReferencesHold nextMapping := by
  apply (Database.RowReferencesHold_iff _ _).mpr
  intro position table found
  apply (Table.RowReferencesHold_iff _ _ _ _).mpr
  intro key declared row member
  rcases Database.table_append_cases aligned object found with old | empty
  · have link : nextMapping.link position key = mapping.link position key := by
      simp only [ForeignKeyMapping.link_eq, same position table old key declared]
    rw [link, ForeignKeyLink.satisfied_appendEmpty database aligned object]
    exact (Table.RowReferencesHold_iff _ _ _ _).mp
      ((Database.RowReferencesHold_iff _ _).mp holds position table old) key declared row member
  · rw [empty] at member; cases member

end Belay.Sqlite.Model
