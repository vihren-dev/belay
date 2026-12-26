module

public import Belay.Sqlite.Model.Catalog.AddColumnReadLaws
public import Belay.Sqlite.Model.Catalog.ParentMapLaws
public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges

public section

set_option doc.verso true

/-! ADD COLUMN and the comparison of a foreign key. The new cell is the last of each row of its
table, so a comparison that reads only the old cells gives the same result before and after. -/

namespace Belay.Sqlite.Model

/-- For every row cells, appended cells and position below the number of cells: reading the
position of the longer list gives the same cell. Proof sketch: an indexed lookup below the length
of the left list stays in the left list after appending. -/
theorem getD_append_below (values extra : List Value) {position : Nat} (below : position < values.length) :
    (values ++ extra).getD position .null = values.getD position .null := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left below]

/-- For every link, parent key, cells and appended cells: if every selected child position is below
the number of cells, the selected child values are the same for the longer list. Proof sketch: each
selected position reads the same cell ({name}`getD_append_below`). -/
theorem childValues_append (link : ForeignKeyLink) (key : ParentKey) (values extra : List Value)
    (below : ∀ position ∈ childPositions link key, position < values.length) :
    childValues link key (values ++ extra) = childValues link key values := by
  simp only [childValues_eq]
  exact List.map_congr_left fun position member => getD_append_below values extra (below position member)

/-- For every link, cells and appended cells: if every child position that the link reads
({name}`ForeignKeyLink.childReads`) is below the number of cells, the NULL test of the link gives
the same result for the longer list. Proof sketch: the located case is
{name}`childValues_append`; the other case reads the declaration columns, each of which reads the
same cell. -/
theorem ForeignKeyLink.hasNull_append (link : ForeignKeyLink) (values extra : List Value)
    (below : ∀ position ∈ link.childReads, position < values.length) :
    link.hasNull (values ++ extra) = link.hasNull values := by
  simp only [ForeignKeyLink.hasNull_eq]
  rw [ForeignKeyLink.childReads_eq] at below
  cases selected : link.parent with
  | located place key =>
    simp only [selected] at below
    dsimp only
    rw [childValues_append link key values extra below]
  | missing | mismatch _ =>
    simp only [selected] at below
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨position, member, same⟩ <;> refine ⟨position, member, ?_⟩
    · rwa [getD_append_below values extra (below position member)] at same
    · rwa [getD_append_below values extra (below position member)]

/-- For every database, link, row and appended cells: if every child position that the link reads
is below the number of cells of the row, the link is satisfied by the row with the cells appended
exactly when it is satisfied by the row. Proof sketch: the NULL test is
{name}`ForeignKeyLink.hasNull_append`, and the parent search reads the child cells through
{name}`childValues_append`. -/
theorem ForeignKeyLink.satisfied_append (database : Database) (link : ForeignKeyLink) (row : Row)
    (extra : List Value) (below : ∀ position ∈ link.childReads, position < row.values.length) :
    link.satisfied database (row.appendValues extra) = link.satisfied database row := by
  have null := link.hasNull_append row.values extra below
  simp only [ForeignKeyLink.satisfied_eq]
  simp only [Row.appendValues_eq, null]
  cases selected : link.parent with
  | missing | mismatch _ => rfl
  | located place key =>
    rw [ForeignKeyLink.childReads_eq] at below
    simp only [selected] at below
    dsimp only
    cases database.catalog.tableAt place with
    | none => rfl
    | some shape => simp only [parentFound_eq, childValues_append link key row.values extra below]

/-- For every table entry, column, function supplying appended cells, parent key, pairs of child and parent positions,
child values and row: if the pairs read only parent columns below the width and the row has exactly
the width, the lookup of a row in the entry with the column appended, over the row with the cells
appended, gives the same result as over the row. Proof sketch: the pairs read the same column
definition and the same cell. -/
theorem indexHolds_appendColumn (shape : CatalogTable) (column : CatalogColumn) (extra : List Value)
    (pairs : List (Nat × Nat)) (values : List Value) (row : Row)
    (below : ∀ pair ∈ pairs, pair.2 < shape.columns.length) (wide : row.values.length = shape.columns.length) :
    indexHolds {shape with columns := shape.columns ++ [column]} pairs values (row.appendValues extra) =
      indexHolds shape pairs values row := by
  simp only [indexHolds_eq]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  refine forall_congr' fun entry => imp_congr_right fun member => ?_
  obtain ⟨⟨place, position⟩, value⟩ := entry
  have inside : position < shape.columns.length := below (place, position) (List.of_mem_zip member).1
  simp only [Row.appendValues_eq, List.getElem?_append_left inside,
    getD_append_below row.values extra (wide ▸ inside)]

/-- For every table entry, column, function supplying appended cells, parent key, link, child values and rows: if the
key reads only parent columns below the width and every row has exactly the width, the parent
search over the rows with the cells appended, in the entry with the column appended, gives the same
result as over the rows. Proof sketch: a rowid key reads the unchanged rowids, and a key of columns
is {name}`indexHolds_appendColumn` for each row. -/
theorem parentFound_appendColumn (shape : CatalogTable) (column : CatalogColumn) (extra : Row → List Value)
    (key : ParentKey) (link : ForeignKeyLink) (values : List Value) (rows : List Row)
    (below : key.ReadsBelow shape.columns.length) (wide : ∀ row ∈ rows, row.values.length = shape.columns.length) :
    parentFound {shape with columns := shape.columns ++ [column]} key link values
        (rows.map (fun row => row.appendValues (extra row))) none = parentFound shape key link values rows none := by
  cases key with
  | rowid => simp [parentFound_eq, List.any_map, Function.comp_def, Row.appendValues_eq]
  | columns pairs =>
    rw [ParentKey.readsBelow_columns_iff] at below
    simp only [parentFound_eq, Option.any_none, Bool.false_or, List.any_map, Function.comp_def]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨row, member, holds⟩ <;> refine ⟨row, member, ?_⟩
    · rwa [indexHolds_appendColumn shape column (extra row) pairs _ row below (wide row member)] at holds
    · rwa [indexHolds_appendColumn shape column (extra row) pairs _ row below (wide row member)]

/-- For every database, target holding a table with wide rows, column, value function, link and row: if the
link finds its parent in the target only through a key that reads parent columns below the width of
the table, the link is satisfied by the row after {name}`Database.extendColumn` exactly when it is
satisfied before. The row is the same row, so this does not cover a child row of the target, which
gains a cell ({name}`ForeignKeyLink.satisfied_append`). A link whose parent is another table, a
missing parent or a mismatch requires nothing. Proof sketch: a parent other than the target keeps
its definition and rows; for the target, {name}`parentFound_appendColumn`. -/
theorem ForeignKeyLink.satisfied_addColumn (database : Database) (target : Nat) (column : CatalogColumn)
    (value : Row → Value) {table : Table} (found : database.table target = some table) (wide : table.RowsWide)
    (link : ForeignKeyLink) (row : Row)
    (reads : ∀ key, link.parent = .located target key → key.ReadsBelow table.shape.columns.length) :
    link.satisfied (database.extendColumn target column value) row = link.satisfied database row := by
  simp only [ForeignKeyLink.satisfied_eq]
  cases selected : link.parent with
  | missing | mismatch _ => rfl
  | located place key =>
    dsimp only
    by_cases here : place = target
    · subst here
      have shape : database.catalog.tableAt place = some table.shape := Database.tableAt_of_table found
      have after := Catalog.tableAt_addColumn_same column shape
      have rows : (database.extendColumn place column value).rowsAt place =
          table.rows.map (fun row => row.appendValues [Value.store column.affinity (value row)]) := by
        simp [Database.rowsAt_eq, Database.table_extendColumn column value found, Table.extendColumns]
      have rowsOld : database.rowsAt place = table.rows := by simp [Database.rowsAt_eq, found]
      change (link.hasNull row.values || match (database.catalog.addColumn place column).tableAt place with
        | some shape' => parentFound shape' key link row.values ((database.extendColumn place column value).rowsAt place) none
        | none => false) = _
      rw [after, rows, rowsOld, shape]
      simp only [parentFound_appendColumn table.shape column (fun r => [Value.store column.affinity (value r)]) key link
        row.values table.rows (reads key selected) (fun _ h => wide.length_eq h)]
    · have tableSame := Catalog.tableAt_addColumn_other database.catalog column here
      have rowsSame : (database.extendColumn target column value).rowsAt place = database.rowsAt place := by
        simp only [Database.rowsAt_eq, Database.table_extendColumn_other database column value here]
      change (link.hasNull row.values || match (database.catalog.addColumn target column).tableAt place with
        | some shape' => parentFound shape' key link row.values ((database.extendColumn target column value).rowsAt place) none
        | none => false) = _
      rw [tableSame, rowsSame]
      rfl

/-! Foreign-key atoms through ADD COLUMN on a database, with separate row-mapping and
parent-selection premises. The new column adds declarations to its table and one cell to each
row of it. -/

/-- For every database, supplied mappings and an ADD COLUMN at a target that holds a table: if the
database has row references under the first mapping, the table meets {name}`Database.AddColumnReads`,
the second mapping agrees with the first on every old declaration, and each new declaration of
the column is satisfied by each old row with the new cell appended, the database after
{name}`Database.extendColumn` has row references under the second mapping. Rows of other tables are
unchanged and the parent selection may change. Proof sketch: an old declaration keeps its
comparison for the old row ({name}`ForeignKeyLink.satisfied_addColumn`) and for the row with the cell
appended ({name}`ForeignKeyLink.satisfied_append`); the new declarations are the last premise. -/
theorem Database.RowReferencesHold.addColumn {database : Database} {mapping nextMapping : ForeignKeyMapping}
    (holds : database.RowReferencesHold mapping) {target : Nat} {table : Table}
    (found : database.table target = some table) (reads : database.AddColumnReads mapping target table)
    (column : CatalogColumn) (value : Row → Value)
    (same : ∀ position oldTable, database.table position = some oldTable →
      ∀ key ∈ oldTable.shape.allForeignKeys, nextMapping.parent position key = mapping.parent position key)
    (newKeys : ∀ key ∈ column.foreignKeys, ∀ row ∈ table.rows,
      (nextMapping.link target key).satisfied (database.extendColumn target column value)
        (row.appendValues [Value.store column.affinity (value row)]) = true) :
    (database.extendColumn target column value).RowReferencesHold nextMapping := by
  simp only [Database.RowReferencesHold_iff, Table.RowReferencesHold_iff] at holds ⊢
  intro position grown present key declared row member
  have unchanged : ∀ oldTable, database.table position = some oldTable → key ∈ oldTable.shape.allForeignKeys →
      ∀ old ∈ oldTable.rows, (nextMapping.link position key).satisfied (database.extendColumn target column value) old =
        true := by
    intro oldTable oldFound oldDeclared old oldMember
    have link : nextMapping.link position key = mapping.link position key := by
      simp only [ForeignKeyMapping.link_eq, same position oldTable oldFound key oldDeclared]
    rw [link, ForeignKeyLink.satisfied_addColumn database target column value found reads.wide _ old
      fun comparison selected => reads.parents position oldTable oldFound key oldDeclared comparison (by simpa only [ForeignKeyMapping.link_eq] using selected)]
    exact holds position oldTable oldFound key oldDeclared old oldMember
  by_cases here : position = target
  · subst here
    rw [Database.table_extendColumn column value found, Option.some.injEq] at present
    subst present
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    rcases (CatalogTable.mem_allForeignKeys_appendColumn table.shape column key).mp declared with oldDeclared | fresh
    · have link : nextMapping.link position key = mapping.link position key := by
        simp only [ForeignKeyMapping.link_eq, same position table found key oldDeclared]
      rw [ForeignKeyLink.satisfied_append _ _ _ _ (by
        rw [link]
        have width := reads.wide.length_eq oldMember
        intro place inside
        exact width ▸ reads.children key oldDeclared place inside)]
      exact unchanged table found oldDeclared old oldMember
    · exact newKeys key fresh old oldMember
  · rw [Database.table_extendColumn_other database column value here] at present
    exact unchanged grown present declared row member

end Belay.Sqlite.Model
