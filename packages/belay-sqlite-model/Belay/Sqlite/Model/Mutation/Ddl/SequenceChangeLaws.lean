module

public import Belay.Sqlite.Model.Mutation.Ddl.SequenceChanges
public import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Writes.AutomaticKeyLaws
import all Belay.Sqlite.Model.Mutation.Ddl.SequenceChanges

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- DROP applies the ownership edit after removing the objects. Proof by definition. -/
theorem Database.dropWithSequence_eq (database : Database) (positions : List Nat) :
    database.dropWithSequence positions = (database.drop positions).editSequence (database.catalog.dropEntry positions) :=
  by rfl

/-- RENAME applies the ownership edit to the new catalog. Proof by definition. -/
theorem Database.renameWithSequence_eq (database : Database) (renamed : Catalog) :
    database.renameWithSequence renamed =
      ({ database with catalog := renamed } : Database).editSequence (database.catalog.renameEntry renamed) :=
  by rfl

/-- An ownership edit keeps the catalog. Only a row store can change. -/
theorem Database.editSequence_catalog (db : Database) (edit : Value → Option Value) :
    (db.editSequence edit).catalog = db.catalog := by
  simp only [editSequence]
  repeat' split
  all_goals first | rfl | apply Database.setRows_catalog

/-- A table at any position other than the sequence table stays unchanged.
Proof sketch: only the located position can receive new rows. -/
theorem Database.editSequence_table (database : Database) (edit : Value → Option Value) {position : Nat}
    (other : ∀ index shape, database.catalog.findTable Catalog.sequenceName = some (index, shape) → position ≠ index) :
    (database.editSequence edit).table position = database.table position := by
  simp only [editSequence]
  repeat' split
  all_goals first | rfl | exact database.table_setRows_other _ (other _ _ (by assumption))

/-- Any invariant preserved by checked row writes survives a sequence edit.
Proof sketch: the guard checks every resulting row, all keys and the rowids. -/
theorem Database.editSequence_keeps {property : Database → Prop} (laws : WriteLaws property)
    {db : Database} (edit : Value → Option Value) (holds : property db) :
    property (db.editSequence edit) := by
  simp only [editSequence]
  repeat' split
  all_goals first | exact holds | skip
  rename_i table found checked
  simp only [Bool.and_eq_true] at checked
  exact laws.write db _ table _ holds found ((Bool.and_eq_true _ _).mpr checked.1.2)
    fun row member => Or.inr (List.all_eq_true.mp checked.2 row member)

/-- Selected foreign keys still hold after an ownership edit.
Proof sketch: the changed store is outside every selected link, so its
replacement leaves the count of violations at zero. -/
theorem Database.editSequence_references (db : Database) (edit : Value → Option Value)
    (holds : db.RowReferencesHold db.catalog.foreignKeyMapping) :
    (db.editSequence edit).RowReferencesHold (db.editSequence edit).catalog.foreignKeyMapping := by
  apply (Database.foreignKeyViolations_zero _).mp
  simp only [editSequence]
  repeat' split
  all_goals first | exact db.foreignKeyViolations_zero.mpr holds | skip
  rename_i checked
  simp only [Bool.and_eq_true] at checked
  rw [Database.foreignKeyViolations_setRows_outside _ _ _ (Catalog.outsideLinks_sound checked.1.1.2)]
  exact db.foreignKeyViolations_zero.mpr holds

/-- Dropping no objects leaves every entry intact. Proof sketch: each
row maps to itself, and storing the same list changes no position. -/
theorem Database.dropWithSequence_nil (database : Database) : database.dropWithSequence [] = database := by
  rw [dropWithSequence_eq, Database.drop_nil]
  have set (position : Nat) (rows : List Row) (f : Row → Option Row)
      (stored : rows = database.rows.getD position []) (same : ∀ row, f row = some row) :
      database.setRows position (rows.filterMap f) = database := by
    rw [funext same, List.filterMap_some, stored, Database.setRows_eq]
    by_cases h : position < database.rows.length
    · simp [List.getD_eq_getElem?_getD, h]
    · rw [List.set_eq_of_length_le (by omega)]
  simp only [editSequence]
  repeat' split
  all_goals first | rfl | skip
  rename_i table found checked
  refine set _ _ _ (Database.table_rows_eq found) ?_
  intro row
  split
  · rename_i owner high eq
    simp [Catalog.dropEntry, ← eq]
  · rfl

end Belay.Sqlite.Model
