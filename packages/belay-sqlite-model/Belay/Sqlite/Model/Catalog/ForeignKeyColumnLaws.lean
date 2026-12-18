module

public import Belay.Sqlite.Model.Catalog.ParentKeyLookup
import Belay.Sqlite.Model.Catalog.ParentMapLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The child columns that a link reads: the selected projection of a located parent
({name}`childPositions`), else the declaration columns, as {lit}`ForeignKeyLink.hasNull` reads
them. -/
def ForeignKeyLink.childReads (link : ForeignKeyLink) : List Nat :=
  match link.parent with
  | .located _ key => childPositions link key
  | .missing | .mismatch _ => link.key.columns

/-- Whether a parent key reads only the parent columns below the width: a rowid key reads no
column, and a key of columns reads the parent position of each pair. -/
def ParentKey.ReadsBelow (width : Nat) : ParentKey → Prop
  | .rowid => True
  | .columns pairs => ∀ pair ∈ pairs, pair.2 < width

/-- A located parent determines the child projection. Otherwise the declaration supplies it.
Proof sketch: expand the child projection. -/
theorem ForeignKeyLink.childReads_eq (link : ForeignKeyLink) :
    link.childReads = match link.parent with
      | .located _ key => childPositions link key
      | .missing | .mismatch _ => link.key.columns := by rfl

/-- A composite key reads only existing parent cells exactly when each parent index is in bounds.
Proof sketch: reduce the column case of the key predicate. -/
theorem ParentKey.readsBelow_columns_iff (width : Nat) (pairs : List (Nat × Nat)) :
    ParentKey.ReadsBelow width (.columns pairs) ↔ ∀ pair ∈ pairs, pair.2 < width := by rfl

/-- For every shape, column and key: the key is a declaration of the shape with the column appended
exactly when it is a declaration of the shape or of the column. Proof sketch: the declarations are
those of the columns, then those of the table constraints. -/
theorem CatalogTable.mem_allForeignKeys_appendColumn (shape : CatalogTable) (column : CatalogColumn)
    (key : ForeignKey) :
    key ∈ ({shape with columns := shape.columns ++ [column]} : CatalogTable).allForeignKeys ↔
      key ∈ shape.allForeignKeys ∨ key ∈ column.foreignKeys := by
  simp only [CatalogTable.allForeignKeys_eq, List.flatMap_append, List.flatMap_singleton, List.mem_append]
  constructor
  · rintro ((inColumns | inNew) | inTable)
    · exact .inl (.inl inColumns)
    · exact .inr inNew
    · exact .inl (.inr inTable)
  · rintro ((inColumns | inTable) | inNew)
    · exact .inl (.inl inColumns)
    · exact .inr inTable
    · exact .inl (.inr inNew)

end Belay.Sqlite.Model
