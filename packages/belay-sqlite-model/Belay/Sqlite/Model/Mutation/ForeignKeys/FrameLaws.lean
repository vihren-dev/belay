module

public import Belay.Sqlite.Model.Catalog.Exec
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
import Belay.Sqlite.Model.Catalog.ParentMapLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws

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

/-- A drop preserves row references under the supplied transported mapping if every located
parent read by every surviving child's declared key is kept. Removed child tables impose no
condition. The condition covers mappings supplied by callers,
even when their targets do not name tables. Supporting indexes may be removed. Proof sketch:
each remaining child is the old table at its new position, and every mapped parent retains its
column definitions and rows. The independent row frame then applies. -/
theorem Database.RowReferencesHold.drop {database : Database} {mapping : ForeignKeyMapping}
    (holds : database.RowReferencesHold mapping) (positions : List Nat) (transported : ForeignKeyMapping)
    (mappingMoved : ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys,
        transported.parent (keptBelow positions child) key = (mapping.parent child key).transport (keptBelow positions))
    (parentsKept : ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys, ∀ parent comparison,
        mapping.parent child key = .located parent comparison → !positions.contains parent) :
    (database.drop positions).RowReferencesHold transported := by
  apply holds.frame (move := keptBelow positions)
  intro position table present
  obtain ⟨old, kept, moved, found⟩ := Database.table_drop_cases present
  subst position
  refine ⟨old, table, found, ⟨fun _ member => member, fun _ member => member,
    mappingMoved old table found kept, ?_⟩⟩
  intro key declared
  apply ParentLink.rowFrame_of_located
  intro parent comparison selected
  have kept := parentsKept old table found kept key declared parent comparison selected
  constructor
  · rw [Database.drop_catalog, Catalog.tableAt_drop_kept _ kept]
  · rw [Database.rowsAt_eq, Database.rowsAt_eq, database.table_drop_kept positions kept]

/-- Conditions on the catalog-removal stage of DROP, for supplied old and new mappings.
For every surviving declared child/key, either all current child rows have NULL under the
new mapping, or the old mapping transports and all its located parents remain. Removed
children impose nothing. Apply this to the actual implicit DELETE result when enforcement
is on; it constrains mappings and retained rows rather than assuming the final row atom. -/
def Database.DropForeignKeyFrame (database : Database) (positions : List Nat)
    (mapping transported : ForeignKeyMapping) : Prop :=
  ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys,
        (∀ row ∈ table.rows, (transported.link (keptBelow positions child) key).hasNull row.values = true) ∨
        (transported.parent (keptBelow positions child) key =
          (mapping.parent child key).transport (keptBelow positions) ∧
          ∀ parent comparison, mapping.parent child key = .located parent comparison → !positions.contains parent)

/-- For every supplied mapping, dropping objects preserves row references if they hold
initially and each surviving child/key has one of two frames: all its rows have NULL under
the next mapping, or its old mapping transports and every located parent is kept. Removed
children impose nothing. The NULL case also permits removal of a referenced parent after
a successful implicit DELETE. Proof sketch: the NULL branch satisfies each row directly;
the retained-parent branch transports the old comparison through the position shift. -/
theorem Database.RowReferencesHold.drop_of_null_or_kept {database : Database} {mapping : ForeignKeyMapping}
    (holds : database.RowReferencesHold mapping) (positions : List Nat) (transported : ForeignKeyMapping)
    (frames : database.DropForeignKeyFrame positions mapping transported) :
    (database.drop positions).RowReferencesHold transported := by
  simp only [Database.RowReferencesHold_iff, Table.RowReferencesHold_iff] at holds ⊢
  intro position table present key declared row member
  obtain ⟨old, kept, rfl, found⟩ := Database.table_drop_cases present
  rcases frames old table found kept key declared with nullable | ⟨moved, retained⟩
  · simp only [ForeignKeyLink.satisfied_eq, nullable row member, Bool.true_or]
  · have frame : (mapping.parent old key).RowFrame (keptBelow positions) database (database.drop positions) := by
      apply ParentLink.rowFrame_of_located
      intro parent comparison selected
      have parentKept := retained parent comparison selected
      constructor
      · rw [Database.drop_catalog, Catalog.tableAt_drop_kept _ parentKept]
      · rw [Database.rowsAt_eq, Database.rowsAt_eq, database.table_drop_kept positions parentKept]
    have same : transported.link (keptBelow positions old) key =
        {mapping.link old key with
          child := keptBelow positions old
          parent := (mapping.link old key).parent.transport (keptBelow positions)} := by
      simp only [ForeignKeyMapping.link_eq, moved]
    rw [same]
    exact (ForeignKeyLink.satisfied_transport database (database.drop positions) (keptBelow positions)
      (mapping.link old key) (keptBelow positions old) row (by simpa only [ForeignKeyMapping.link_eq] using frame)).trans
      (holds old table found key declared row member)

/-- The DROP frame checks each surviving child declaration independently.
Proof sketch: unfold the frame predicate. -/
theorem Database.dropForeignKeyFrame_iff (database : Database) (positions : List Nat)
    (mapping transported : ForeignKeyMapping) :
    database.DropForeignKeyFrame positions mapping transported ↔
  ∀ child table, database.table child = some table → !positions.contains child →
      ∀ key ∈ table.shape.allForeignKeys,
        (∀ row ∈ table.rows, (transported.link (keptBelow positions child) key).hasNull row.values = true) ∨
        (transported.parent (keptBelow positions child) key =
          (mapping.parent child key).transport (keptBelow positions) ∧
          ∀ parent comparison, mapping.parent child key = .located parent comparison → !positions.contains parent) := Iff.rfl

end Belay.Sqlite.Model
