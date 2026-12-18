module

public import Belay.Sqlite.Model.Catalog.ParentKeyLookup
import all Belay.Sqlite.Model.Catalog.ParentKeyLookup
import all Belay.Sqlite.Model.Catalog.ParentKeys
import all Belay.Sqlite.Model.Catalog.CatalogObjects

public section

set_option doc.verso true

/-! The origin of parent columns and rowid aliases selected by a foreign key. -/

namespace Belay.Sqlite.Model

/-- For every eligible index marked as the primary key, each column belongs to the
parent primary key. Proof sketch: only the synthesized primary index has this flag. -/
theorem Catalog.parentIndexes_primary_column {catalog : Catalog} {position : Nat} {parent : CatalogTable}
    {index : List (Nat × Collation)} (member : (true, index) ∈ catalog.parentIndexes position parent)
    {column : Nat × Collation} (inside : column ∈ index) : column.1 ∈ parent.primaryKey := by
  unfold Catalog.parentIndexes at member
  simp only [List.mem_append] at member
  rcases member with (primary | unique) | created
  · split at primary
    · simp at primary
    · simp only [List.mem_singleton, Prod.mk.injEq, true_and] at primary
      subst index
      obtain ⟨selected, selectedMember, equal⟩ := List.mem_map.mp inside
      subst column
      exact selectedMember
  · obtain ⟨key, _, equal⟩ := List.mem_map.mp unique
    cases equal
  · obtain ⟨object, _, selected⟩ := List.mem_filterMap.mp created
    cases kind : object.entry with
    | table table | view table => simp [kind] at selected
    | trigger trigger => simp [kind] at selected
    | index created =>
      simp only [kind] at selected
      split at selected
      · cases selected
      · obtain ⟨found, _, equal⟩ := Option.map_eq_some_iff.mp selected
        cases equal

/-- Each column pair in a catalog-selected key either comes from the primary
key of a declaration without parent names or belongs to an explicit index
mapping. Proof sketch: split the two branches of column key selection and
read the chosen pair from the zip or the successful index lookup. -/
theorem Catalog.parentKey_pair_source {catalog : Catalog} {position : Nat} {parent : CatalogTable}
    {key : ForeignKey} {pairs : List (Nat × Nat)}
    (found : catalog.parentKey position parent key = some (.columns pairs))
    {pair : Nat × Nat} (member : pair ∈ pairs) :
    (key.referenced.isEmpty = true ∧ pair.2 ∈ parent.primaryKey) ∨
      ∃ index, matchIndex parent key index = some pairs := by
  unfold Catalog.parentKey at found
  extract_lets aliasNamed indexes at found
  split at found
  · cases found
  · split at found
    · rename_i implicit
      cases chosen : indexes.find? (·.1) with
      | none => simp [chosen] at found
      | some item =>
        simp only [chosen, Option.bind_some] at found
        split at found
        · cases found
          have indexMember := List.mem_of_find?_eq_some chosen
          have primary := List.find?_some chosen
          have parentMember := (List.of_mem_zip member).2
          obtain ⟨column, columnMember, equal⟩ := List.mem_map.mp parentMember
          have declared : column.1 ∈ parent.primaryKey := by
            apply Catalog.parentIndexes_primary_column (catalog := catalog) (position := position) (parent := parent)
              (index := item.2) (column := column) _ columnMember
            have same : (true, item.2) = item := by cases item; simp_all
            simpa only [same] using indexMember
          exact .inl ⟨implicit, equal ▸ declared⟩
        · cases found
    · obtain ⟨selected, matched, equal⟩ := Option.map_eq_some_iff.mp found
      cases equal
      obtain ⟨index, _, matchFound⟩ := List.exists_of_findSome?_eq_some matched
      exact .inr ⟨index.2, matchFound⟩

/-- For every selected rowid parent key, the table has an alias and the declaration
either omits parent names or names that alias alone. Proof sketch: this is the rowid
branch of {name}`Catalog.parentKey`; index branches return column keys. -/
theorem Catalog.parentKey_rowid_named {catalog : Catalog} {position : Nat} {parent : CatalogTable} {key : ForeignKey}
    (found : catalog.parentKey position parent key = some .rowid) :
    (match parent.rowidAlias, key.referenced with
    | some _, [] => true
    | some alias, [name] => (parent.columns[alias]?).any (·.name.sameName name)
    | some _, _ :: _ :: _ | none, _ => false) = true := by
  unfold Catalog.parentKey at found
  extract_lets aliasNamed indexes at found
  split at found
  · rename_i chosen
    exact (Bool.and_eq_true_iff.mp chosen).2
  · split at found
    · cases selected : indexes.find? (·.1) with
      | none => simp [selected] at found
      | some item =>
        simp only [selected, Option.bind_some] at found
        split at found <;> cases found
    · obtain ⟨selected, _, equal⟩ := Option.map_eq_some_iff.mp found
      cases equal

end Belay.Sqlite.Model
