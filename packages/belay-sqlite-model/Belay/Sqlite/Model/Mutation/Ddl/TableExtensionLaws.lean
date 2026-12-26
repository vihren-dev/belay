module

public import Belay.Sqlite.Model.Catalog.ParentCoverageLaws
public import Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.Ddl.AddColumnLaws
import all Belay.Sqlite.Model.Mutation.Ddl.CatalogChanges

public section

set_option doc.verso true

/-! Schema extension preserves existing tables, rowids and projections of old columns. -/

namespace Belay.Sqlite.Model

/-- There exists a list of trailing columns with row functions whose affinity-applied extension of the before
table equals the after table. This includes equality through an empty extension.
Use it to preserve old cells and physical row identities. -/
def TableExtends (before after : Table) : Prop :=
  ∃ columns, after = before.extendColumns columns

/-- For every catalog position and table present before execution, there exists a
table present after execution that satisfies {name}`TableExtends`. An empty before
database imposes no requirement. New tables are allowed. -/
def DatabaseExtends (before after : Database) : Prop :=
  ∀ position table, before.table position = some table →
    ∃ result, after.table position = some result ∧ TableExtends table result

/-- Every table extends itself, witnessed by an empty list of appended columns. -/
theorem TableExtends.refl (table : Table) : TableExtends table table :=
  ⟨[], by simp [Table.extendColumns, Row.appendValues_eq]⟩

/-- Whenever a before table extends to a middle table and that middle table
extends to an after table, the before table extends to the after table. The proof
composes each later function with the first extension and concatenates the lists; it assumes nothing about application contracts. -/
theorem TableExtends.trans (first : TableExtends before middle)
    (second : TableExtends middle after) : TableExtends before after := by
  obtain ⟨a, rfl⟩ := first
  obtain ⟨b, rfl⟩ := second
  let grow := fun row : Row =>
    row.appendValues (a.map fun (column, value) => Value.store column.affinity (value row))
  refine ⟨a ++ b.map (fun pair => (pair.1, pair.2 ∘ grow)), ?_⟩
  simp [Table.extendColumns, grow, Row.appendValues_eq, List.map_map, Function.comp_def, List.append_assoc]

/-- Every database extends itself: each present table is retained unchanged.
This includes an empty database, where the table premise is always false. -/
theorem DatabaseExtends.refl (database : Database) : DatabaseExtends database database :=
  fun _ table present => ⟨table, present, TableExtends.refl table⟩

/-- If a before database extends to a middle database and the middle extends to
an after database, the before extends to the after. The proof retrieves each
present intermediate table and composes its table extension witnesses. -/
theorem DatabaseExtends.trans (first : DatabaseExtends before middle)
    (second : DatabaseExtends middle after) : DatabaseExtends before after := by
  intro position table present
  obtain ⟨intermediate, present', growth⟩ := first position table present
  obtain ⟨result, present'', growth'⟩ := second position intermediate present'
  exact ⟨result, present'', growth.trans growth'⟩

/-- For every database, name and catalog table, CREATE TABLE ({name}`Catalog.createTable`
with an empty row list appended) extends the database: every table present before is
present and unchanged. No condition is imposed on the new table. -/
theorem DatabaseExtends.create (database : Database) (name : Identifier) (table : CatalogTable) :
    DatabaseExtends database
      { catalog := database.catalog.createTable name table, rows := database.rows ++ [[]] } :=
  fun _ old present => ⟨old, by
    simpa only [Database.createTable_eq] using Database.table_createTable name table present,
    TableExtends.refl old⟩

/-- For every database and object, appending the object to the catalog and an empty row list
extends the database, as CREATE INDEX and CREATE TRIGGER do: every table keeps its position and
is unchanged. Proof sketch: {name}`Database.table_append` keeps each present table at its
position, and {name}`TableExtends.refl` extends it by no columns. -/
theorem DatabaseExtends.append (database : Database) (object : CatalogObject) :
    DatabaseExtends database { catalog := database.catalog ++ [object], rows := database.rows ++ [[]] } :=
  fun _ old present => ⟨old, Database.table_append object present, TableExtends.refl old⟩

/-- For every present table, column and value function, {name}`Database.extendColumn` at its position
extends the database. Other tables are unchanged. The proof separates the selected
position from the others. -/
theorem DatabaseExtends.add (database : Database) (position : Nat) (table : Table) (column : CatalogColumn)
    (value : Row → Value) (present : database.table position = some table) :
    DatabaseExtends database (database.extendColumn position column value) := by
  intro other old oldPresent
  by_cases same : other = position
  · subst other
    have equal : old = table := Option.some.inj (oldPresent.symm.trans present)
    subst old
    exact ⟨table.extendColumns [(column, value)], Database.table_extendColumn column value present, ⟨_, rfl⟩⟩
  · exact ⟨old, (Database.table_extendColumn_other database column value same).trans oldPresent,
      TableExtends.refl old⟩

/-- For every table extension, the ordered list of after rowids equals the
before list. The proof unfolds value extension; duplicate rowids are not excluded
by this statement. -/
theorem TableExtends.rowids (extension : TableExtends before after) :
    after.rows.map Row.rowid = before.rows.map Row.rowid := by
  obtain ⟨columns, rfl⟩ := extension
  simp [Table.extendColumns, Row.appendValues_eq, List.map_map, Function.comp_def]

/-- For every table extension whose before rows each have the before column
width, taking that many values from every after row gives the exact ordered
before value lists. With no rows the claim is vacuous. The proof unfolds value
extension and uses the width assumption for each row. -/
theorem TableExtends.oldValues (extension : TableExtends before after)
    (width : ∀ row ∈ before.rows, row.values.length = before.shape.columns.length) :
    after.rows.map (fun row => row.values.take before.shape.columns.length) =
      before.rows.map Row.values := by
  obtain ⟨columns, rfl⟩ := extension
  simp only [Table.extendColumns, List.map_map]
  apply List.map_congr_left
  intro row member
  simp [Row.appendValues_eq, ← width row member]

/-- For every before/after table and name list, assume {name}`TableExtends`,
one old cell per original column in every old row, and old {name}`Covers`.
Then the two projections are equal, including rowids, duplicates and every cell.
With no rows width is vacuous; with no names coverage is vacuous and rowids remain.
Use this to prove view preservation. The proof retains old column positions and
uses row width to read their cells before the appended values. -/
theorem TableExtends.project (extension : TableExtends before after)
    (width : ∀ row ∈ before.rows, row.values.length = before.shape.columns.length)
    (covered : Covers before names) : after.project names = before.project names := by
  obtain ⟨columns, rfl⟩ := extension
  simp only [Table.project_eq, Table.extendColumns, List.map_map]
  apply List.map_congr_left
  intro row member
  apply Prod.ext
  · simp [Row.appendValues_eq]
  · apply List.map_congr_left
    intro name named
    obtain ⟨index, found⟩ := covered.locate named
    have bound : index < row.values.length := by
      rw [width row member]
      exact columnPosition_lt found
    simp [Row.appendValues_eq, found, columnPosition_append found, List.getElem?_append_left bound]

/-- For every row, retain its rowid and select the cells at the column positions, in
order; a position beyond a row's width selects {name}`Option.none`. -/
def Table.projectPositions (table : Table) (positions : List Nat) : List (Int × List (Option Value)) :=
  table.rows.map fun row => (row.rowid, positions.map (row.values[·]?))

/-- For every before/after table and position list, assume {name}`TableExtends`,
one old cell per original column in every old row, and every position below the
old width. Then the position projections are equal, including rowids. With no
rows width is vacuous. The proof reads each cell before the appended values. -/
theorem TableExtends.projectPositions (extension : TableExtends before after)
    (width : ∀ row ∈ before.rows, row.values.length = before.shape.columns.length)
    (inside : ∀ position ∈ positions, position < before.shape.columns.length) :
    after.projectPositions positions = before.projectPositions positions := by
  obtain ⟨columns, rfl⟩ := extension
  simp only [Table.projectPositions, Table.extendColumns, List.map_map]
  apply List.map_congr_left
  intro row member
  apply Prod.ext
  · simp [Row.appendValues_eq]
  · apply List.map_congr_left
    intro position listed
    have bound : position < row.values.length := by rw [width row member]; exact inside position listed
    simp [Row.appendValues_eq, List.getElem?_append_left bound]

/-- For every given key, require the supplied predicate on its column positions and
their projected rows. With no keys this requires nothing. Supply the desired SQLite
comparison and NULL meaning, or any other logical key predicate; this flexible
primitive selects neither a comparator nor a nonnullness rule. -/
def Table.KeysValid (meaning : List Nat → List (Int × List (Option Value)) → Prop) (keys : List (List Nat))
    (table : Table) : Prop :=
  ∀ key ∈ keys, meaning key (table.projectPositions key)

/-- For every before/after table, key list and key predicate, assume
{name}`TableExtends`, correct old row widths, every key position below the old
width and old {name}`Table.KeysValid`. Then key validity holds after. With no keys
the premises are vacuous. The proof rewrites each key projection to the old one. -/
theorem TableExtends.keysValid (extension : TableExtends before after)
    (width : ∀ row ∈ before.rows, row.values.length = before.shape.columns.length)
    (inside : ∀ key ∈ keys, ∀ position ∈ key, position < before.shape.columns.length)
    (valid : before.KeysValid meaning keys) : after.KeysValid meaning keys := by
  intro key member
  rw [extension.projectPositions width (inside key member)]
  exact valid key member

#print axioms TableExtends.keysValid

end Belay.Sqlite.Model
