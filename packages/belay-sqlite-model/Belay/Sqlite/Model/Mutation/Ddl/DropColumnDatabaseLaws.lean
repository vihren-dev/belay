module

public import Belay.Sqlite.Model.Catalog.ParentMapLaws
public import Belay.Sqlite.Model.Catalog.ParentSchemaLaws
public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Mutation.Ddl.DropColumnCellLaws
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
public import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropShapeLaws
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Ddl.OutlineDatabaseLaws
import Belay.Sqlite.Model.Mutation.Ddl.OutlineForeignKeyLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Resolution.Ddl.ColumnDropKeyLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
import all Belay.Sqlite.Model.Mutation.Ddl.DropColumnCellLaws

public section

set_option doc.verso true

/-! The tables of a database after ALTER TABLE DROP COLUMN (ADR 0019, D4). The database with the catalog
without the column ({lit}`Catalog.dropColumn`) and the rows without the cell has the table at the position
without its column ({lit}`Table.dropColumn`) and every other table as it was. The database that the run stores
has the catalog of the statement instead, which has the outline of that catalog, so a fact about the rows that
the outline keeps ({lit}`Database.EveryTable.of_outline`) passes from the one database to the other. -/

namespace Belay.Sqlite.Model

/-- For every rows, position, other position and function that maps the empty list to the empty list: the list at
the other position, after the function was applied to the list at the changed position, is the function applied to
the list there when the two positions are the same, and the list before otherwise. The empty-list premise covers a
position after the end of the rows, where both sides read the empty list. Proof
sketch: {lit}`List.getElem?_modify`. -/
theorem rows_modify_getD (rows : List (List Row)) (position other : Nat) (change : List Row → List Row)
    (empty : change [] = []) :
    (rows.modify position change).getD other [] = if position = other then change (rows.getD other []) else rows.getD other [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getD_eq_getElem?_getD]
  by_cases same : position = other
  · cases rows[other]? <;> simp [same, empty]
  · cases rows[other]? <;> simp [same]

/-- For every database, position, index and table at the position: the table of the database with the catalog
after the drop and the rows without the cell ({name}`Database.dropColumn`) is, at the position, the table without
its column ({name}`Table.dropColumn`), and at every other position the table before. Proof sketch: the tables of
the catalog ({name}`Catalog.tableAt_dropColumn_same`, {name}`Catalog.tableAt_dropColumn_other`) and the rows
({name}`rows_modify_getD`). -/
theorem Database.table_dropColumn (database : Database) {position index : Nat} {shape : CatalogTable}
    (found : database.catalog.tableAt position = some shape) (other : Nat) :
    (database.dropColumn position index (database.catalog.dropColumn position index)).table other =
      if position = other then (database.table position).map (Table.dropColumn index) else database.table other := by
  simp only [Database.table_eq, Database.dropColumn]
  rw [rows_modify_getD _ _ _ _ rfl]
  by_cases same : position = other
  · subst same
    simp [Catalog.tableAt_dropColumn_same found, found, Table.dropColumn]
  · simp [same, Catalog.tableAt_dropColumn_other _ index (Ne.symm same)]

/-- For every database, position, index and catalog that the model runs as a DROP COLUMN
({name}`Database.runsDropColumn`): the catalog has a table at the position that the column can leave, no index of
the catalog reads the column, and the catalog of the statement has the outline and the selected parents of the catalog
after the drop. Proof sketch: the two tests of the definition, {name}`Catalog.droppable_spec` and
{name}`Catalog.keepsOutline_eq`. -/
theorem Database.runsDropColumn_spec {database : Database} {position index : Nat} {stored : Catalog}
    (runs : database.runsDropColumn position index stored = true) :
    (∃ shape, database.catalog.tableAt position = some shape ∧ shape.DropsCleanly index ∧
      ∀ object ∈ database.catalog, ∀ definition, object.entry = .index definition →
        definition.readsColumn position index = false) ∧
    stored.outline = (database.catalog.dropColumn position index).outline ∧
    stored.selectedParents = (database.catalog.dropColumn position index).selectedParents := by
  obtain ⟨droppable, kept⟩ := Bool.and_eq_true_iff.mp runs
  exact ⟨Catalog.droppable_spec droppable, Catalog.keepsOutline_eq kept⟩

/-- For every database, two facts about tables, position, index and table at the position: if the database has the
first fact in every table, the first fact at another position gives the second, and the first fact at the position gives
the second for the table without the column, the database with the catalog after the drop and the rows without the
cell has the second fact in every table. Proof sketch: {name}`Database.table_dropColumn`. -/
theorem Database.EveryTable.dropColumn {database : Database} {fact fact' : Nat → Table → Prop} {position index : Nat}
    {shape : CatalogTable} (found : database.catalog.tableAt position = some shape) (every : database.EveryTable fact)
    (others : ∀ other table, other ≠ position → fact other table → fact' other table)
    (dropped : ∀ table, database.table position = some table → fact position table →
      fact' position (table.dropColumn index)) :
    (database.dropColumn position index (database.catalog.dropColumn position index)).EveryTable fact' := by
  rw [Database.EveryTable_iff] at every ⊢
  intro other table present
  rw [Database.table_dropColumn database found other] at present
  by_cases same : position = other
  · subst same
    simp only [↓reduceIte] at present
    obtain ⟨first, hfirst, rfl⟩ := Option.map_eq_some_iff.mp present
    exact dropped first hfirst (every position first hfirst)
  · simp only [same, ↓reduceIte] at present
    exact others other table (Ne.symm same) (every other table present)

/-- DROP COLUMN installs the supplied catalog. Proof sketch: project the updated database. -/
theorem Database.dropColumn_catalog (database : Database) (position index : Nat) (stored : Catalog) :
    (database.dropColumn position index stored).catalog = stored := by rfl

/-- The catalog supplied to DROP COLUMN does not affect the stored rows.
Proof sketch: both updates remove the same cell from each row. -/
theorem Database.dropColumn_with_catalog (database : Database) (position index : Nat) (stored other : Catalog) :
    database.dropColumn position index stored =
      { database.dropColumn position index other with catalog := stored } := by rfl

/-- For every parent index avoiding the removed column, the comparison on any row is unchanged.
Proof sketch: each pair still reads the same cell, affinity and collation. -/
theorem indexHolds_dropColumn (shape : CatalogTable) (index : Nat) (pairs : List (Nat × Nat))
    (values : List Value) (row : Row) (free : ∀ pair ∈ pairs, pair.2 ≠ index) :
    indexHolds (shape.dropColumnAt index) (pairs.map fun p => (p.1, dropPosition index p.2)) values
      (row.dropValue index) = indexHolds shape pairs values row := by
  simp only [indexHolds_eq, List.zip_map_left, List.all_map]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  refine forall_congr' fun entry => imp_congr_right fun member => ?_
  obtain ⟨⟨child, pos⟩, value⟩ := entry
  have other : pos ≠ index := free (child, pos) (List.of_mem_zip member).1
  simp only [Function.comp_apply, Prod.map, id_eq, CatalogTable.columns_dropColumnAt,
    List.getD_eq_getElem?_getD, Row.dropValue_cell]
  rw [dropColumn_getElem? _ _ _ _ other, dropSource_dropPosition other]
  cases shape.columns[pos]? <;> simp [indexAffinity_eq, CatalogColumn.affinity_dropColumn]

/-- For every database, position, index, shape, link and row, assume the catalog has that
shape at the position ({name}`Catalog.tableAt`) and the selected parent avoids the removed
column ({name}`ParentLink.avoidsColumn`). The link with its parent positions adjusted is
satisfied in the edited database exactly when the original link was satisfied in the
original database, using the same child row on both sides. Proof sketch: rowids survive,
{name}`indexHolds_dropColumn` preserves index comparisons and other tables retain their rows. -/
theorem ForeignKeyLink.satisfied_dropParent {database : Database} {position index : Nat} {shape : CatalogTable}
    (found : database.catalog.tableAt position = some shape) (link : ForeignKeyLink) (row : Row)
    (free : link.parent.avoidsColumn position index = true) :
    ({link with parent := link.parent.dropColumn position index} : ForeignKeyLink).satisfied
      (database.dropColumn position index (database.catalog.dropColumn position index)) row =
      link.satisfied database row := by
  simp only [ForeignKeyLink.satisfied_eq, ForeignKeyLink.hasNull_eq, Database.dropColumn_catalog]
  cases selected : link.parent with
  | missing | mismatch _ => simp [ParentLink.dropColumn_eq]
  | located slot key =>
    rw [selected] at free
    simp only [ParentLink.dropColumn_eq, Database.rowsAt_eq, Database.table_dropColumn database found slot]
    by_cases same : slot = position
    · subst slot
      simp only [↓reduceIte, Catalog.tableAt_dropColumn_same found, found, Option.map_map]
      cases key with
      | rowid =>
        simp only [ParentKey.dropColumn_eq, parentFound_eq, childValues_eq, childPositions_eq]
        cases database.table position <;> simp [Table.dropColumn, List.any_map, Row.dropValue, Function.comp_def]
      | columns pairs =>
        simp only [ParentLink.avoidsColumn_eq, List.all_eq_true, bne_iff_ne] at free
        simp only [ParentKey.dropColumn_eq, parentFound_eq, childValues_eq, childPositions_eq, List.map_map,
          Option.any_none, Bool.false_or]
        cases database.table position with
        | none => rfl
        | some table =>
          simp only [Option.map_some, Option.getD_some, Function.comp_apply, Table.dropColumn, List.any_map]
          congr 2
          funext parent
          exact indexHolds_dropColumn shape index pairs _ parent free
    · rw [Catalog.tableAt_dropColumn_other _ index same]
      simp only [same, Ne.symm same, ↓reduceIte, parentFound_eq, childValues_eq]
      cases key <;> simp [childPositions_eq]

/-- For every link the drop preserves whether it is located. Proof sketch: split by link kind. -/
@[simp] theorem ParentLink.isLocated_dropColumn (link : ParentLink) (position index : Nat) :
    (link.dropColumn position index).isLocated = link.isLocated := by
  cases link <;> simp [ParentLink.dropColumn_eq]

/-- For every database and drop accepted by {name}`Catalog.droppable`, every table found
after the drop and every foreign key of that table, there is an original table at the
same place, an original key and a move of child positions giving the new key.
The original selection avoids the removed cell ({name}`ParentLink.avoidsColumn`).
Looking up the original key in the new catalog gives the original parent link with
its parent positions shifted ({name}`ParentLink.dropColumn`). Each new row has an
original row with equal cells at all corresponding child positions. Proof sketch:
{name}`Catalog.droppable_foreign` for the parent and
{name}`CatalogTable.mem_allForeignKeys_dropColumnAt` for the altered child table. -/
theorem Database.foreignKey_of_drop {database : Database} {position index : Nat}
    (ok : database.catalog.droppable position index = true) {place : Nat} {after : Table}
    (found : (database.dropColumn position index (database.catalog.dropColumn position index)).table place = some after)
    {key' : ForeignKey} (member : key' ∈ after.shape.allForeignKeys) :
    ∃ before, database.table place = some before ∧ ∃ key ∈ before.shape.allForeignKeys, ∃ move : Nat → Nat,
      key' = key.mapColumns move ∧
      (database.catalog.parentLink key).avoidsColumn position index = true ∧
      (database.catalog.dropColumn position index).parentLink key =
        (database.catalog.parentLink key).dropColumn position index ∧
      ∀ row' ∈ after.rows, ∃ row ∈ before.rows, ∀ child ∈ key.columns,
        row'.values.getD (move child) .null = row.values.getD child .null := by
  obtain ⟨shape, shapeFound, clean, _⟩ := Catalog.droppable_spec ok
  obtain ⟨object, at_position, _⟩ : ∃ object, database.catalog[position]? = some object ∧ object.entry = .table shape := by
    rw [Catalog.tableAt_eq] at shapeFound
    rcases hold : database.catalog[position]? with _ | ⟨n, e⟩
    · simp [hold] at shapeFound
    · cases e <;> simp_all
  rw [Database.table_dropColumn database shapeFound place] at found
  by_cases same : position = place
  · subst same
    simp only [↓reduceIte] at found
    obtain ⟨before, beforeFound, rfl⟩ := Option.map_eq_some_iff.mp found
    have beforeShape : before.shape = shape := by
      simp only [Database.table_eq, shapeFound, Option.map_some, Option.some.injEq] at beforeFound
      rw [← beforeFound]
    simp only [Table.dropColumn] at member
    rw [beforeShape] at member
    obtain ⟨key, inKeys, unnamed, rfl⟩ := CatalogTable.mem_allForeignKeys_dropColumnAt clean member
    have other := Catalog.droppable_foreign ok at_position shapeFound inKeys
    refine ⟨before, beforeFound, key, beforeShape ▸ inKeys, dropPosition index, rfl,
      other.1, other.2, ?_⟩
    · intro row' rowMember
      obtain ⟨row, inRows, rfl⟩ := List.mem_map.mp rowMember
      refine ⟨row, inRows, fun child inKey => ?_⟩
      have differs : child ≠ index := fun same => unnamed (same ▸ inKey)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Row.dropValue_cell,
        dropSource_dropPosition differs]
  · simp only [same, ↓reduceIte] at found
    have shapeAt : database.catalog.tableAt place = some after.shape := by
      rw [Database.table_eq] at found
      obtain ⟨_, present, rfl⟩ := Option.map_eq_some_iff.mp found
      exact present
    have other := Catalog.droppable_foreign ok at_position shapeAt member
    exact ⟨after, found, key', member, id, by simp, other.1, other.2, fun row h => ⟨row, h, fun _ _ => rfl⟩⟩

/-! The independent foreign-key facts after ALTER TABLE DROP COLUMN (ADR 0019, D4). A database that holds its row
references and has compatible parent schemas keeps both when the model runs a DROP COLUMN. The facts are stated
under the mapping of the catalog of the statement; neither of them is part of {lit}`Database.Valid`. -/

/-- For every database, position and index that the model runs as a DROP COLUMN with the catalog after the drop, and
every database that holds its row references: the database with the rows without the cell holds the row references of
the catalog after the drop. Proof sketch: a foreign key after the drop comes from one before it
({name}`Database.foreignKey_of_drop`), and a row finds its parent by the same cells in the same parent rows
({name}`ForeignKeyLink.satisfied_mapChildren`). -/
theorem Database.RowReferencesHold.dropColumn_catalog {database : Database} {position index : Nat}
    (holds : database.RowReferencesHold database.catalog.foreignKeyMapping)
    (ok : database.catalog.droppable position index = true) :
    (database.dropColumn position index (database.catalog.dropColumn position index)).RowReferencesHold
      (database.catalog.dropColumn position index).foreignKeyMapping := by
  simp only [Database.RowReferencesHold_iff, Table.RowReferencesHold_iff] at holds ⊢
  intro place after found key' member row' rowMember
  obtain ⟨before, beforeFound, key, inKeys, move, rfl, free, linked, rows⟩ := Database.foreignKey_of_drop ok found member
  obtain ⟨row, inRows, cells⟩ := rows row' rowMember
  simp only [ForeignKeyMapping.link_eq, Catalog.foreignKeyMapping_parent] at holds ⊢
  obtain ⟨shape, shapeFound, _⟩ := Catalog.droppable_spec ok
  let next := database.catalog.dropColumn position index
  have same := ForeignKeyLink.satisfied_dropParent shapeFound ⟨place, key, database.catalog.parentLink key⟩ row free
  have parents : (ForeignKeyLink.mk place key (next.parentLink key)).satisfied
      (database.dropColumn position index next) row = true := by
    rw [show next.parentLink key = _ from linked]
    exact same.trans (holds place before beforeFound key inKeys row inRows)
  refine (ForeignKeyLink.satisfied_mapChildren (link := ⟨place, key, next.parentLink key⟩)
    (move := move) (by simp [ForeignKey.mapColumns_eq]) (Catalog.parentLink_mapColumns next key move)
    cells ?_ (fun _ _ _ => ⟨rfl, rfl⟩)).trans parents
  intro parent chosen located
  exact Catalog.parentLink_children next key located _ rfl

/-- For every database and position and index that the model runs as a DROP COLUMN, and every database with
compatible parent schemas: the database with the rows without the cell has compatible parent schemas under the
mapping of the catalog after the drop. Proof sketch: a foreign key after the drop comes from one before it
({name}`Database.foreignKey_of_drop`) and finds the same parent, which is located as before. -/
theorem Database.ParentSchemasCompatible.dropColumn_catalog {database : Database} {position index : Nat}
    (compatible : database.ParentSchemasCompatible database.catalog.foreignKeyMapping)
    (ok : database.catalog.droppable position index = true) :
    (database.dropColumn position index (database.catalog.dropColumn position index)).ParentSchemasCompatible
      (database.catalog.dropColumn position index).foreignKeyMapping := by
  simp only [Database.ParentSchemasCompatible_iff, Table.ParentSchemasCompatible_iff] at compatible ⊢
  intro place after found key' member
  obtain ⟨before, beforeFound, key, inKeys, move, rfl, _, linked, _⟩ := Database.foreignKey_of_drop ok found member
  have located := (compatible place before beforeFound key inKeys).1
  exact ⟨by simpa [Catalog.foreignKeyMapping_parent, Catalog.parentLink_mapColumns, linked] using located,
    Catalog.foreignKeyMapping_parent _ _ _⟩

/-- For every database that holds its row references, and every position, index and catalog that the model runs as a
DROP COLUMN: the database after the drop holds the row references of the stored catalog. Proof sketch:
{name}`Database.RowReferencesHold.dropColumn_catalog`, then the stored catalog has the outline and the selected
parents of the catalog after the drop ({name}`Database.RowReferencesHold.of_outline`). -/
theorem Database.RowReferencesHold.dropColumn {database : Database} {position index : Nat} {stored : Catalog}
    (holds : database.RowReferencesHold database.catalog.foreignKeyMapping)
    (runs : database.runsDropColumn position index stored = true) :
    (database.dropColumn position index stored).RowReferencesHold stored.foreignKeyMapping := by
  obtain ⟨_, outline, parents⟩ := Database.runsDropColumn_spec runs
  exact Database.RowReferencesHold.of_outline (database := database.dropColumn position index
    (database.catalog.dropColumn position index))
    (holds.dropColumn_catalog (Bool.and_eq_true_iff.mp runs).1) outline parents

/-- For every database with compatible parent schemas, and every position, index and catalog that the model runs as a
DROP COLUMN: the database after the drop has compatible parent schemas under the mapping of the stored catalog. Proof
sketch: {name}`Database.ParentSchemasCompatible.dropColumn_catalog`, then
{name}`Database.ParentSchemasCompatible.of_outline`. -/
theorem Database.ParentSchemasCompatible.dropColumn {database : Database} {position index : Nat} {stored : Catalog}
    (compatible : database.ParentSchemasCompatible database.catalog.foreignKeyMapping)
    (runs : database.runsDropColumn position index stored = true) :
    (database.dropColumn position index stored).ParentSchemasCompatible stored.foreignKeyMapping := by
  obtain ⟨_, outline, parents⟩ := Database.runsDropColumn_spec runs
  exact Database.ParentSchemasCompatible.of_outline (database := database.dropColumn position index
    (database.catalog.dropColumn position index))
    (compatible.dropColumn_catalog (Bool.and_eq_true_iff.mp runs).1) outline parents

end Belay.Sqlite.Model
