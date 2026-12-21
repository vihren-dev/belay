module

public import Belay.Sqlite.Model.Resolution.Ddl.ConstraintKeys
import all Belay.Sqlite.Model.Resolution.Ddl.ConstraintKeys

public section

set_option doc.verso true

/-! Membership in the constraint keys that SQLite assigns indexes to. -/

namespace Belay.Sqlite.Model

/-- An indexed primary key has at least one column, by the first test
in the indexing decision. -/
theorem CatalogTable.primaryIndexed_nonempty {table : CatalogTable}
    (indexed : table.primaryIndexed = true) : table.primaryKey.isEmpty = false := by
  simp [primaryIndexed] at indexed
  simpa using indexed.1

/-- For every table and entry of {name}`CatalogTable.constraintKeys`: the entry is a UNIQUE key
of the table that is not marked as the primary key, or the primary key, marked as such, when it
has an index ({name}`CatalogTable.primaryIndexed`).
Proof sketch: the entry is in the UNIQUE keys before or after the primary key, which {lit}`take` and
{lit}`drop` keep, or it is the primary key. -/
theorem CatalogTable.of_mem_constraintKeys {table : CatalogTable} {entry : List Nat × Bool × Bool}
    (member : entry ∈ table.constraintKeys) :
    (entry.2.2 = false ∧ entry.1 ∈ table.uniqueKeys) ∨
      (entry.2.2 = true ∧ entry.1 = table.primaryKey ∧ table.primaryIndexed = true) := by
  have ofUnique : ∀ entry ∈ table.uniqueKeys.zipIdx.map (fun (positions, index) =>
      (positions, table.uniqueAlgorithm index == some ConflictAlgorithm.replace, false)), entry.2.2 = false ∧ entry.1 ∈ table.uniqueKeys := by
    intro entry found
    obtain ⟨⟨positions, index⟩, inZip, rfl⟩ := List.mem_map.mp found
    exact ⟨rfl, List.fst_mem_of_mem_zipIdx inZip⟩
  unfold CatalogTable.constraintKeys at member
  split at member
  · rcases List.mem_append.mp member with front | back
    · rcases List.mem_append.mp front with taken | primary
      · exact .inl (ofUnique entry (List.mem_of_mem_take taken))
      · simp only [List.mem_singleton] at primary
        subst primary
        exact .inr ⟨rfl, rfl, by assumption⟩
    · exact .inl (ofUnique entry (List.mem_of_mem_drop back))
  · exact .inl (ofUnique entry member)

/-- For every table and UNIQUE key of it: {name}`CatalogTable.constraintKeys` has the key, not
marked as the primary key.
Proof sketch: the key has an index in the list, so its entry is in the mapped {lit}`zipIdx`, which
the split by {lit}`take` and {lit}`drop` keeps. -/
theorem CatalogTable.mem_constraintKeys_of_unique {table : CatalogTable} {positions : List Nat}
    (member : positions ∈ table.uniqueKeys) : ∃ replace, (positions, replace, false) ∈ table.constraintKeys := by
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
  have inZip : (positions, index) ∈ table.uniqueKeys.zipIdx := List.mem_zipIdx_iff_getElem?.mpr found
  have inUniques := List.mem_map_of_mem (f := fun ((positions, index) : List Nat × Nat) =>
    (positions, table.uniqueAlgorithm index == some ConflictAlgorithm.replace, false)) inZip
  refine ⟨table.uniqueAlgorithm index == some ConflictAlgorithm.replace, ?_⟩
  unfold CatalogTable.constraintKeys
  split
  · rw [← List.take_append_drop table.uniqueBeforePrimary (List.map _ _)] at inUniques
    simp only [List.mem_append] at inUniques ⊢
    rcases inUniques with taken | dropped
    · exact .inl (.inl taken)
    · exact .inr dropped
  · exact inUniques

/-- For every table with an index of its primary key ({name}`CatalogTable.primaryIndexed`):
{name}`CatalogTable.constraintKeys` has the primary key, marked as such.
Proof sketch: the definition inserts the primary key when it has an index. -/
theorem CatalogTable.mem_constraintKeys_of_primary {table : CatalogTable} (indexed : table.primaryIndexed = true) :
    ∃ replace, (table.primaryKey, replace, true) ∈ table.constraintKeys := by
  refine ⟨table.primaryKeyAlgorithm == some ConflictAlgorithm.replace, ?_⟩
  unfold CatalogTable.constraintKeys
  simp [indexed]

/-- For every table whose primary key is not empty and has no index
({name}`CatalogTable.primaryIndexed`): the primary key is the rowid alias alone.
Proof sketch: {name}`CatalogTable.primaryIndexed` is false for a key that is not empty only when it
is the alias. -/
theorem CatalogTable.alias_of_not_indexed {table : CatalogTable} (nonempty : table.primaryKey ≠ [])
    (unindexed : table.primaryIndexed = false) : ∃ position, table.rowidAlias = some position ∧ table.primaryKey = [position] := by
  unfold CatalogTable.primaryIndexed at unindexed
  cases alias : table.rowidAlias with
  | none => cases primary : table.primaryKey <;> simp_all
  | some position => exact ⟨position, rfl, by cases primary : table.primaryKey <;> simp_all⟩

end Belay.Sqlite.Model
