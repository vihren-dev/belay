module

public import Belay.Sqlite.Model.Query.Calm.ParentLookup
public import Belay.Sqlite.Model.Query.Calm.RowReferenceLaws
import Belay.Sqlite.Model.Query.Calm.RowReferenceFrameLaws
public import Belay.Sqlite.Model.Catalog.CatalogDrop
import Belay.Sqlite.Model.Catalog.DropKeyLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Catalog.RowsShapedLaws

import Belay.Sqlite.Model.Catalog.ForeignKeyMappingLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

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
