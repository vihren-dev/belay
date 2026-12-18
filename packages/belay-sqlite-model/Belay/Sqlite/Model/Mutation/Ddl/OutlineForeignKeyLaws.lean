module

public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
public import Belay.Sqlite.Model.Query.Exec -- shake: keep (ADR 0036 D4)
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.ParentMapLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Ddl.OutlineDatabaseLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges

public section

set_option doc.verso true

/-! The foreign-key facts that a rename keeps. A rename writes the new name of a table or a
column into the foreign keys that name it, and the run of a rename stores the new catalog only
when each foreign key selects the same parent ({lit}`Catalog.selectedParents`). A child row then
finds its parent in the same rows by the same child columns, so a database that has its row
references and compatible parent schemas keeps both. -/

namespace Belay.Sqlite.Model

/-- The foreign keys of the blanked table are the blanked foreign keys of the table, in the same
order. Proof sketch: the lists of the columns map and flatten. -/
theorem CatalogTable.allForeignKeys_blankNames (table : CatalogTable) :
    table.blankNames.allForeignKeys = table.allForeignKeys.map ForeignKey.blankNames := by
  simp [CatalogTable.allForeignKeys_eq, CatalogTable.blankNames, List.flatMap_map, List.map_flatMap, CatalogColumn.blankNames]

/-- For every foreign keys that have one form after {name}`ForeignKey.blankNames`: the same child
columns. Proof sketch: blanking keeps the columns. -/
theorem ForeignKey.columns_of_blankNames {first second : ForeignKey} (same : first.blankNames = second.blankNames) :
    first.columns = second.columns :=
  congrArg (fun key => key.columns) same

/-- For every tables with one shape after {name}`CatalogTable.blankNames` and every foreign key of
the second table: the first table has a foreign key with the same blanked form at the same place,
and two functions that agree on the keys of the tables in order agree there. Proof sketch: the
blanked lists of foreign keys are equal ({name}`CatalogTable.allForeignKeys_blankNames`), so the
keys at an index have equal forms, and a list of values mapped from the keys agrees at the index. -/
theorem CatalogTable.foreignKey_of_blankNames {first second : CatalogTable}
    (same : first.blankNames = second.blankNames) {firstValue secondValue : ForeignKey → ParentLink}
    (values : second.allForeignKeys.map secondValue = first.allForeignKeys.map firstValue)
    {key : ForeignKey} (member : key ∈ second.allForeignKeys) :
    ∃ other ∈ first.allForeignKeys, other.blankNames = key.blankNames ∧ firstValue other = secondValue key := by
  have blanked := congrArg CatalogTable.allForeignKeys same
  rw [CatalogTable.allForeignKeys_blankNames, CatalogTable.allForeignKeys_blankNames] at blanked
  obtain ⟨index, below, found⟩ := List.getElem_of_mem member
  have lengths : first.allForeignKeys.length = second.allForeignKeys.length := by
    simpa using congrArg List.length blanked
  have belowFirst : index < first.allForeignKeys.length := lengths ▸ below
  refine ⟨first.allForeignKeys[index], List.getElem_mem belowFirst, ?_, ?_⟩
  · have at_index := congrArg (·[index]?) blanked
    simp only [List.getElem?_map, List.getElem?_eq_getElem belowFirst, List.getElem?_eq_getElem below, Option.map_some,
      Option.some.injEq] at at_index
    rw [at_index, found]
  · have at_index := congrArg (·[index]?) values
    simp only [List.getElem?_map, List.getElem?_eq_getElem belowFirst, List.getElem?_eq_getElem below, Option.map_some,
      Option.some.injEq] at at_index
    rw [← at_index, found]

/-- For every tables with one shape after {name}`CatalogTable.blankNames`: the index lookup of
{name}`indexHolds` is the same function. Proof sketch: it reads the affinity and the collation of
the parent column at each position, and the column of the other table at the position is the blanked
form of the column ({name}`CatalogTable.column_of_blankNames`). -/
theorem indexHolds_of_blankNames {first second : CatalogTable} (same : first.blankNames = second.blankNames) :
    indexHolds second = indexHolds first := by
  funext pairs values row
  rw [indexHolds_eq, indexHolds_eq]
  congr 1
  funext entry
  obtain ⟨⟨_, position⟩, value⟩ := entry
  dsimp only
  cases found : first.columns[position]? with
  | none =>
    cases other : second.columns[position]? with
    | none => rfl
    | some column =>
      obtain ⟨back, backFound, _⟩ := CatalogTable.column_of_blankNames same.symm other
      simp [found] at backFound
  | some column =>
    obtain ⟨other, otherFound, blanked⟩ := CatalogTable.column_of_blankNames same found
    have declared := congrArg CatalogColumn.declaredType blanked
    have strict := congrArg CatalogColumn.strictType blanked
    have collation := congrArg CatalogColumn.collation blanked
    simp only [CatalogColumn.blankNames] at declared strict collation
    simp [otherFound, indexAffinity_eq, CatalogColumn.affinity_eq, declared, strict, collation]

/-- For every tables with one shape after {name}`CatalogTable.blankNames`, links with the same
child columns and every key: the lookup of a parent row {name}`parentFound` gives the same
result. Proof sketch: the child values read the child columns only, and the index lookup is the
same function ({name}`indexHolds_of_blankNames`). -/
theorem parentFound_of_blankNames {first second : CatalogTable} (same : first.blankNames = second.blankNames)
    {firstLink secondLink : ForeignKeyLink} (columns : secondLink.key.columns = firstLink.key.columns)
    (key : ParentKey) (values : List Value) (rows : List Row) (itself : Option Row) :
    parentFound second key secondLink values rows itself = parentFound first key firstLink values rows itself := by
  have keyed : childValues secondLink key values = childValues firstLink key values := by
    cases key <;> simp [childValues_eq, childPositions_eq, columns]
  rw [parentFound_eq, parentFound_eq]
  rw [keyed, indexHolds_of_blankNames same]

/-- For every database and catalog with its outline, and position: the rows at the position in the
database with the catalog are the rows of the database. Proof sketch: the table at the position is
absent in both catalogs or in neither ({name}`Catalog.tableAt_of_outline`), and the rows are those of the
database. -/
theorem Database.rowsAt_of_outline {database : Database} {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) (position : Nat) :
    ({ database with catalog := renamed } : Database).rowsAt position = database.rowsAt position := by
  have shapes := Catalog.tableAt_of_outline same position
  simp only [Database.rowsAt_eq, Database.table_eq]
  cases renamedShape : renamed.tableAt position with
  | none =>
    cases oldShape : database.catalog.tableAt position with
    | none => rfl
    | some shape => simp [renamedShape, oldShape] at shapes
  | some shape =>
    cases oldShape : database.catalog.tableAt position with
    | none => simp [renamedShape, oldShape] at shapes
    | some other => simp

/-- For every database, catalog with its outline and links of one position with the same child
columns and the same parent: a row satisfies the link in the database with the catalog exactly
when it satisfies the link in the database ({name}`ForeignKeyLink.satisfied`). Proof sketch: the
NULL test and the child values read the child columns and the parent; the parent row is looked up
in the same rows ({name}`Database.rowsAt_of_outline`) of a parent table with the same shape after the
names ({name}`parentFound_of_blankNames`). -/
theorem ForeignKeyLink.satisfied_of_outline {database : Database} {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) {firstLink secondLink : ForeignKeyLink}
    (columns : secondLink.key.columns = firstLink.key.columns) (parent : secondLink.parent = firstLink.parent)
    (row : Row) :
    secondLink.satisfied { database with catalog := renamed } row = firstLink.satisfied database row := by
  have keyed : ∀ key, childValues secondLink key row.values = childValues firstLink key row.values := by
    intro key
    cases key <;> simp [childValues_eq, childPositions_eq, columns]
  simp only [ForeignKeyLink.satisfied_eq, ForeignKeyLink.hasNull_eq]
  rw [parent]
  cases firstLink.parent with
  | missing => simp [columns]
  | mismatch position => simp [columns]
  | located position key =>
    simp only [keyed]
    congr 1
    have shapes := Catalog.tableAt_of_outline same position
    cases renamedShape : renamed.tableAt position with
    | none =>
      cases oldShape : database.catalog.tableAt position with
      | none => simp
      | some shape => simp [renamedShape, oldShape] at shapes
    | some shape =>
      cases oldShape : database.catalog.tableAt position with
      | none => simp [renamedShape, oldShape] at shapes
      | some other =>
        simp only [renamedShape, oldShape, Option.map_some, Option.some.injEq] at shapes
        rw [Database.rowsAt_of_outline same]
        exact parentFound_of_blankNames shapes.symm columns key row.values _ none

/-! The parents that the foreign keys of a renamed catalog select. The run of a rename stores
the new catalog only when its outline and its selected parents ({lit}`Catalog.selectedParents`) equal
those of the old catalog. A key of a table of the new database then matches a key of the old table
with the same columns and the same parent, so the row references and the parent schema facts that
the old database has hold again. -/

/-- For every catalog and position with a table: the selected parents at the position are the
parents that the keys of the table select. Proof sketch: both lists read the same object of the
catalog at the position. -/
theorem Catalog.selectedParents_tableAt {catalog : Catalog} {position : Nat} {shape : CatalogTable}
    (found : catalog.tableAt position = some shape) :
    catalog.selectedParents[position]? = some (shape.allForeignKeys.map catalog.parentLink) := by
  rw [Catalog.tableAt_eq] at found
  unfold Catalog.selectedParents
  rw [List.getElem?_map]
  cases object : catalog[position]? with
  | none => simp [object] at found
  | some entry =>
    rcases entry with ⟨_, entry⟩
    cases entry <;> simp_all

/-- For every database and catalog with its outline and selected parents, a table of the database
with the catalog and a foreign key of it: the table of the database at the same position has a
foreign key with the same columns that selects the same parent in the catalog of the database, and
the table has the same rows. Proof sketch: the selected parents are equal at the position
({name}`Catalog.selectedParents_tableAt`), and the keys correspond by place
({name}`CatalogTable.foreignKey_of_blankNames`). -/
theorem Database.foreignKey_of_outline {database : Database} {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) (parents : renamed.selectedParents = database.catalog.selectedParents)
    {position : Nat} {second : Table}
    (found : ({ database with catalog := renamed } : Database).table position = some second)
    {key : ForeignKey} (member : key ∈ second.shape.allForeignKeys) :
    ∃ first, database.table position = some first ∧ second.rows = first.rows ∧
      ∃ other ∈ first.shape.allForeignKeys, other.columns = key.columns ∧
        database.catalog.parentLink other = renamed.parentLink key := by
  obtain ⟨first, present, rows, shapes⟩ := Database.table_of_outline same found
  refine ⟨first, present, rows, ?_⟩
  have newShape : renamed.tableAt position = some second.shape := by
    rw [Database.table_eq] at found
    cases shape : renamed.tableAt position with
    | none => simp [shape] at found
    | some other =>
      simp only [shape, Option.map_some, Option.some.injEq] at found
      subst found
      rfl
  have oldShape : database.catalog.tableAt position = some first.shape := by
    rw [Database.table_eq] at present
    cases shape : database.catalog.tableAt position with
    | none => simp [shape] at present
    | some other =>
      simp only [shape, Option.map_some, Option.some.injEq] at present
      subst present
      rfl
  have selected := Catalog.selectedParents_tableAt newShape
  rw [parents, Catalog.selectedParents_tableAt oldShape, Option.some.injEq] at selected
  obtain ⟨other, otherMember, blanked, linked⟩ :=
    CatalogTable.foreignKey_of_blankNames shapes selected.symm member
  exact ⟨other, otherMember, ForeignKey.columns_of_blankNames blanked, linked⟩

/-- For every database whose rows hold their selected row references, and every catalog with its
outline and selected parents: the database with that catalog holds the row references of that
catalog's selection ({name}`Database.RowReferencesHold`). Proof sketch: a key of the new table
matches a key of the old table with the same columns and the same parent
({name}`Database.foreignKey_of_outline`), and the row is looked up in the same rows
({name}`ForeignKeyLink.satisfied_of_outline`). -/
theorem Database.RowReferencesHold.of_outline {database : Database}
    (holds : database.RowReferencesHold database.catalog.foreignKeyMapping) {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) (parents : renamed.selectedParents = database.catalog.selectedParents) :
    ({ database with catalog := renamed } : Database).RowReferencesHold renamed.foreignKeyMapping := by
  simp only [Database.RowReferencesHold_iff, Table.RowReferencesHold_iff] at holds ⊢
  intro position second found key member row rowMember
  obtain ⟨first, present, rows, other, otherMember, columns, linked⟩ :=
    Database.foreignKey_of_outline same parents found member
  rw [rows] at rowMember
  have kept := holds position first present other otherMember row rowMember
  rw [← kept]
  exact ForeignKeyLink.satisfied_of_outline same (firstLink := database.catalog.foreignKeyMapping.link position other)
    (by simpa only [ForeignKeyMapping.link_eq] using columns.symm)
    (by simp [ForeignKeyMapping.link_eq, Catalog.foreignKeyMapping_parent, linked]) row

/-- For every database with compatible parent schemas under its selected mapping, and every
catalog with its outline and selected parents: the database with that catalog has compatible parent
schemas under the mapping of that catalog ({name}`Database.ParentSchemasCompatible`). Proof sketch:
a key of the new table selects the parent of a key of the old table
({name}`Database.foreignKey_of_outline`), so it is located as that one is. -/
theorem Database.ParentSchemasCompatible.of_outline {database : Database}
    (compatible : database.ParentSchemasCompatible database.catalog.foreignKeyMapping) {renamed : Catalog}
    (same : renamed.outline = database.catalog.outline) (parents : renamed.selectedParents = database.catalog.selectedParents) :
    ({ database with catalog := renamed } : Database).ParentSchemasCompatible renamed.foreignKeyMapping := by
  simp only [Database.ParentSchemasCompatible_iff, Table.ParentSchemasCompatible_iff] at compatible ⊢
  intro position second found key member
  obtain ⟨first, present, _, other, otherMember, _, linked⟩ :=
    Database.foreignKey_of_outline same parents found member
  have kept := (compatible position first present other otherMember).1
  simp only [Catalog.foreignKeyMapping_parent] at kept ⊢
  exact ⟨by rw [← linked]; exact kept, trivial⟩

end Belay.Sqlite.Model
