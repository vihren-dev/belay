module

public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import Belay.Sqlite.Model.Forms.FormLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.DatabaseData

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every raw database, position below the number of its row lists and rows: the rows at the
position, after {name}`Database.setRows` at it, are the supplied rows. Proof sketch:
{lit}`List.set` stores the rows at a position below the length. -/
theorem Database.rows_getD_setRows {raw : Database} {position : Nat} (rows : List Row)
    (aligned : position < raw.rows.length) : (raw.setRows position rows).rows.getD position [] = rows := by
  simp [Database.setRows, List.getD_eq_getElem?_getD, List.getElem?_set_self aligned]

/-- For every raw database whose row lists match its catalog, and every table that the lookup of the
catalog finds: the position of the table is below the number of row lists. Proof sketch: the lookup
gives an object of the catalog at the position, so the position is below the length of the catalog,
which is the length of the row lists. -/
theorem Database.position_lt_rows {raw : Database} (shaped : raw.RowsShaped) {name : Identifier}
    {position : Nat} {table : CatalogTable} (found : raw.catalog.findTable name = some (position, table)) :
    position < raw.rows.length := by
  obtain ⟨object, atPosition, -⟩ := Catalog.findTable_some _ _ _ _ found
  rw [shaped.1]
  exact (List.getElem?_eq_some_iff.1 atPosition).1

/-- For every database, name, position and catalog table that the lookup of the catalog finds, the
database has the table at that position: the catalog table with the stored rows of the position.
Proof sketch: {name}`Catalog.findTable_some` gives the object of the catalog at the position, which
is a table; unfold {name}`Database.table` and {name}`Catalog.tableAt`. -/
theorem Database.table_of_findTable (database : Database) (name : Identifier) (position : Nat) (shape : CatalogTable)
    (found : database.catalog.findTable name = some (position, shape)) :
    database.table position = some { shape, rows := database.rows.getD position [] } := by
  obtain ⟨⟨objectName, objectEntry⟩, atPosition, entry, -⟩ := Catalog.findTable_some _ _ _ _ found
  cases entry
  simp [Database.table, Catalog.tableAt, atPosition]

/-- For every catalog, name, position and table: if {name}`Catalog.findTable` finds the table of the
name at the position, then {name}`Catalog.tableAt` gives the table at the position. Proof sketch:
{name}`Catalog.findTable_some` gives the object at the position, and its entry is the table. -/
theorem Catalog.tableAt_of_findTable {catalog : Catalog} {name : Identifier} {position : Nat}
    {table : CatalogTable} (found : catalog.findTable name = some (position, table)) :
    catalog.tableAt position = some table := by
  obtain ⟨object, atPosition, entry, _⟩ := Catalog.findTable_some catalog name position table found
  unfold Catalog.tableAt
  rw [atPosition]
  rcases object with ⟨objectName, objectEntry⟩
  simp only at entry
  subst entry
  rfl

/-! An index with nonempty, bounded keys and a bounded filter preserves catalog validity. -/


open Resolved

/-- For the given width and key term: a column term is at a position below the width, and an
expression term reads below the width. This is what {name}`CatalogIndex.supported` requires of each
term. -/
def KeyTerm.Below (width : Nat) : KeyTerm → Prop
  | .column position => position < width
  | .expression value => value.any (Expr.isColumnFrom width) = false

/-- A column key is in bounds exactly when its position is below the width.
Proof sketch: Reduce the bounds test to its column case. -/
theorem KeyTerm.Below.column_iff (width position : Nat) :
    KeyTerm.Below width (.column position) ↔ position < width := by rfl

/-- An expression key is in bounds when it reads no column outside the width.
Proof sketch: Reduce the bounds test to its expression case. -/
theorem KeyTerm.Below.expression_iff (width : Nat) (value : Resolved.Expr) :
    KeyTerm.Below width (.expression value) ↔ value.any (Expr.isColumnFrom width) = false := by rfl

/-- For every index and width: if
* the index has at least one key;
* the term of every key is below the width ({name}`KeyTerm.Below`);
* the filter of the index, when it has one, reads no column from the width on;

then {name}`CatalogIndex.supported` holds for the index and the width. Proof sketch: the definition
is a conjunction of exactly these facts; the column positions and the expression terms are the
two cases of {name}`KeyTerm.Below`. -/
theorem CatalogIndex.supported_of_below {index : CatalogIndex} {width : Nat}
    (nonempty : index.keys ≠ []) (below : ∀ key ∈ index.keys, key.term.Below width)
    (filter : ∀ resolved, index.filter = some resolved → resolved.any (Expr.isColumnFrom width) = false) :
    index.supported width = true := by
  unfold CatalogIndex.supported
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filterMap, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq]
  refine ⟨⟨⟨nonempty, ?_⟩, ?_⟩, ?_⟩
  · rintro position ⟨key, member, found⟩
    have := below key member
    cases hterm : key.term <;> simp [hterm] at found
    subst found
    simpa [hterm, KeyTerm.Below] using this
  · intro key member
    have := below key member
    cases hterm : key.term <;> simp [hterm, KeyTerm.Below] at this ⊢
    simp [Expr.readsBelow_eq, this]
  · cases present : index.filter with
    | none => rfl
    | some resolved => simp [Expr.readsBelow_eq, filter resolved present]

/-- For every valid catalog, table position, table, name, keys, uniqueness flag and filter: if
* {name}`Catalog.findTable` finds the table at the position;
* the index has any value of the spelling flag ({lit}`exactNames`);
* the name is not reserved;
* the catalog does not find the name;
* the keys are not empty;
* the term of every key is below the number of columns of the table;
* the filter, when there is one, reads no column from that number on;

then the catalog with the index appended ({name}`Catalog.createIndex`) is valid. Proof sketch: the
index is supported under the longer catalog, because the table keeps its position
({name}`Catalog.tableAt_append_of_some`) and {name}`CatalogIndex.supported_of_below` applies;
{name}`Catalog.Valid.append` ends the proof. -/
theorem Catalog.Valid.createIndex {limits : Limits} {catalog : Catalog} {position : Nat}
    {table : CatalogTable} {name tableName : Identifier} {keys : List IndexKey} {unique : Bool}
    {filter : Option Resolved.Expr} {exactNames : Bool} (valid : catalog.Valid limits)
    (found : catalog.findTable tableName = some (position, table)) (notReserved : reservedName name = false)
    (fresh : catalog.find name = none) (nonempty : keys ≠ [])
    (below : ∀ key ∈ keys, key.term.Below table.columns.length)
    (filtered : ∀ resolved, filter = some resolved → resolved.any (Expr.isColumnFrom table.columns.length) = false) :
    (catalog.createIndex name { table := position, keys, unique, filter, exactNames }).Valid limits := by
  refine valid.append _ (fun _ => fresh) ?_
  have present := Catalog.tableAt_append_of_some [{ name, entry := .index { table := position, keys, unique, filter, exactNames } }]
    (Catalog.tableAt_of_findTable found)
  simp only [CatalogObject.supported, notReserved, present, Bool.not_false, Bool.true_and, Option.any_some]
  exact CatalogIndex.supported_of_below nonempty below filtered

/-- For every catalog, name, index and position of a catalog with the index appended, and every table at
the position: the position holds the same table before. Proof sketch: a position below the length reads the
same object; a position at the length holds the index, which is no table. -/
theorem Catalog.tableAt_createIndex {catalog : Catalog} {name : Identifier} {index : CatalogIndex} {position : Nat}
    {table : CatalogTable} (present : (catalog.createIndex name index).tableAt position = some table) :
    catalog.tableAt position = some table := by
  unfold Catalog.createIndex Catalog.tableAt at present
  unfold Catalog.tableAt
  by_cases below : position < catalog.length
  · rwa [List.getElem?_append_left below] at present
  · rw [List.getElem?_append_right (Nat.not_lt.mp below)] at present
    cases same : position - catalog.length with
    | zero => simp [same] at present
    | succ _ => simp [same] at present

/-- For every catalog, name and index: if the catalog with the index appended ({name}`Catalog.createIndex`)
is valid under limits, the index is supported for the width of its table ({name}`CatalogIndex.supported`),
and the table is in the catalog. Proof sketch: the validity gives the support of the appended object, whose
table is a table of the longer catalog; the position of the table is below the length
({name}`Catalog.tableAt_createIndex`). -/
theorem Catalog.createIndex_supported {limits : Limits} {catalog : Catalog} {name : Identifier} {index : CatalogIndex}
    (valid : (catalog.createIndex name index).Valid limits) :
    ((catalog.tableAt index.table).any fun table => index.supported table.columns.length) = true := by
  have supported := valid.object (object := { name, entry := .index index })
    (List.mem_append_right _ (List.mem_singleton_self _))
  simp only [CatalogObject.supported, Bool.and_eq_true] at supported
  obtain ⟨_, table⟩ := supported
  cases found : (catalog.createIndex name index).tableAt index.table with
  | none => simp [found] at table
  | some shape =>
    rw [Catalog.tableAt_createIndex found]
    simpa [found] using table

end Belay.Sqlite.Model
