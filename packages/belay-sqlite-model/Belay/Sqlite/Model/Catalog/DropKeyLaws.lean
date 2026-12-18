module

import Belay.Sqlite.Model.Catalog.DropPositionLaws
public import Belay.Sqlite.Model.Catalog.Database
public import Belay.Sqlite.Model.Catalog.CatalogDrop
public import Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.CatalogDrop
import all Belay.Sqlite.Model.Catalog.Catalog
import all Belay.Sqlite.Model.Catalog.Database
import all Belay.Sqlite.Model.Catalog.ParentKeys
import all Belay.Sqlite.Model.Catalog.Keys

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The condition of DROP for the given catalog and positions: for every position of the catalog
that holds a unique index and that the drop keeps, the drop keeps the position of the index's
table too. Positions that hold a table, a trigger or an index that is not unique, and the
positions that the drop removes, require nothing. -/
def Catalog.DropCondition (catalog : Catalog) (positions : List Nat) : Prop :=
  ∀ place object index, catalog[place]? = some object → object.entry = .index index → index.unique = true →
    place ∉ positions → index.table ∉ positions

/-- For every database, positions, position and table: if the database after
{name}`Database.drop` has the table at the position, the database has the same table, with its
entry and rows, at an old position that the drop keeps and that {name}`keptBelow` moves to the
position. A drop keeps its tables whole: {name}`CatalogEntry.afterDrop` changes only an index.
Proof sketch: a table after the drop is a kept table at a lower position
({name}`exists_keptBelow`), with its entry and its rows ({name}`getElem?_keptAfterDrop`). -/
theorem Database.table_drop_cases {database : Database} {positions : List Nat} {position : Nat} {table : Table}
    (present : (database.drop positions).table position = some table) :
    ∃ old, !positions.contains old ∧ keptBelow positions old = position ∧ database.table old = some table := by
  unfold Database.table at present
  obtain ⟨shape, atShape, same⟩ := Option.map_eq_some_iff.mp present
  have inside : position < (keptAfterDrop positions database.catalog).length := by
    cases atPosition : (database.drop positions).catalog[position]? with
    | none => simp [Catalog.tableAt, atPosition] at atShape
    | some object =>
      have below := (List.getElem?_eq_some_iff.mp atPosition).1
      simpa [Database.drop, Catalog.drop_eq_keptAfterDrop] using below
  obtain ⟨old, kept, moved⟩ := exists_keptBelow positions database.catalog inside
  subst moved
  have entry : (database.drop positions).catalog[keptBelow positions old]? =
      (database.catalog[old]?).map fun object => { object with entry := object.entry.afterDrop positions } := by
    simp only [Database.drop, Catalog.drop_eq_keptAfterDrop, List.getElem?_map, getElem?_keptAfterDrop _ _ kept]
  have oldShape : database.catalog.tableAt old = some shape := by
    unfold Catalog.tableAt at atShape ⊢
    rw [entry] at atShape
    cases atOld : database.catalog[old]? with
    | none => simp [atOld] at atShape
    | some object =>
      rcases object with ⟨name, objectEntry⟩
      cases objectEntry <;> simp_all [CatalogEntry.afterDrop]
  have oldRows : (database.drop positions).rows.getD (keptBelow positions old) [] = database.rows.getD old [] := by
    simp only [List.getD_eq_getElem?_getD, Database.drop_rows, getElem?_keptAfterDrop _ _ kept]
  have found : database.table old = some table := by
    rw [← same, oldRows]
    simp [Database.table, oldShape]
  exact ⟨old, kept, rfl, found⟩

/-- For every position kept by DROP, each unique key at its new position
was already a key at its old position, provided every kept unique index
retains its table. Proof sketch: table keys are unchanged. A surviving
index points at the old table by injectivity of the position mapping. -/
theorem Catalog.DropCondition.key_kept {database : Database} {positions : List Nat}
    (condition : database.catalog.DropCondition positions) {old : Nat}
    (kept : !positions.contains old) (shape : CatalogTable) {key : UniqueKey}
    (member : key ∈ (database.drop positions).catalog.uniqueKeys (keptBelow positions old) shape) :
    key ∈ database.catalog.uniqueKeys old shape := by
  unfold Catalog.uniqueKeys at member ⊢
  rcases List.mem_append.mp member with own | indexed
  · exact List.mem_append_left _ own
  · apply List.mem_append_right
    obtain ⟨after, inDrop, gives⟩ := List.mem_filterMap.mp indexed
    simp only [Database.drop, Catalog.drop_eq_keptAfterDrop, List.mem_map] at inDrop
    obtain ⟨object, inKept, rfl⟩ := inDrop
    obtain ⟨place, placeKept, atPlace⟩ := mem_keptAfterDrop inKept
    rcases object with ⟨name, objectEntry⟩
    cases objectEntry with
    | table _ | view _ => simp [CatalogEntry.afterDrop] at gives
    | trigger _ => simp [CatalogEntry.afterDrop] at gives
    | index index =>
      simp only [CatalogEntry.afterDrop, Bool.and_eq_true, beq_iff_eq] at gives
      split at gives
      · rename_i onTable
        simp only [Option.some.injEq] at gives
        subst gives
        have tableKept := condition place _ index atPlace rfl onTable.2 (by simpa using placeKept)
        have sameTable := keptBelow_injective positions (by simpa using tableKept) kept onTable.1
        exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? atPlace, by simp [sameTable, onTable.2]; rfl⟩
      · simp at gives

end Belay.Sqlite.Model
