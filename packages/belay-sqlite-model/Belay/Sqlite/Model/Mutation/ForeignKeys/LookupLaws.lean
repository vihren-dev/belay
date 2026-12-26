module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Expressions.InProbeLaws
import Belay.Sqlite.Model.Expressions.InValueLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.ParentRowLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Resolution.Select.ExpressionResolutionLaws
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState

public section

set_option doc.verso true

/-! Conditions under which a parent's child scan agrees with a child's parent lookup.
These conditions quantify over future stored rows as well as the rows of an input database.
They expose the comparison premise that enforcement alone does not provide. -/

namespace Belay.Sqlite.Model

/-- For the supplied link, table definitions and comparison key, every pair of stored rows
with no selected NULL child value gives the same Boolean result from {name}`childMatches`
and a lookup in the singleton parent row with {name}`parentFound`. Rows with a selected NULL
value impose nothing. The comparison key must separately be the key selected by the mapping.
This is a comparison property, not a claim that the parent row exists in a database. -/
def ForeignKeyLink.LookupScanConsistent (link : ForeignKeyLink) (child parent : CatalogTable)
    (key : ParentKey) : Prop :=
  ∀ parentRow childRow, parentRow.Stored parent.columns → childRow.Stored child.columns →
    link.hasNull childRow.values = false →
    childMatches child parent link key parentRow childRow =
      parentFound parent key link childRow.values [parentRow] none

/-- For a single selected column pair whose parent has BLOB affinity and whose child has
nonnumeric affinity, the scan and lookup agree for every stored row pair with no selected
NULL. The parent column's collation is unrestricted. The proof reduces both operations
to the same comparison without an affinity conversion. -/
theorem ForeignKeyLink.lookupScanConsistent_blob (link : ForeignKeyLink) (child parent : CatalogTable)
    (childPosition parentPosition : Nat) (childColumn parentColumn : CatalogColumn)
    (childFound : child.columns[childPosition]? = some childColumn)
    (parentFoundColumn : parent.columns[parentPosition]? = some parentColumn)
    (parentAffinity : parentColumn.affinity = .blob)
    (childAffinity : numericAffinity childColumn.affinity = false) :
    link.LookupScanConsistent child parent (.columns [(childPosition, parentPosition)]) := by
  intro parentRow childRow _ _ _
  have comparison := comparisonAffinity_nonnumeric numericAffinity_blob childAffinity
  simp [childMatches, parentCell, childFound, parentFoundColumn, comparison,
    Resolved.comparisonOperands_blob, parentFound_eq, childValues_eq, childPositions_eq, parentAffinity, numericAffinity_blob,
    indexHolds_eq, indexAffinity_eq, Value.store_blob]

/-- For a single selected column pair whose parent and child both have TEXT affinity,
the scan and lookup agree for every stored row pair with no selected NULL, under the
parent column's collation. The proof uses the child's storedness to remove the lookup's
TEXT conversion; neither operation then changes either cell. -/
theorem ForeignKeyLink.lookupScanConsistent_text (link : ForeignKeyLink) (child parent : CatalogTable)
    (childPosition parentPosition : Nat) (childColumn parentColumn : CatalogColumn)
    (childFound : child.columns[childPosition]? = some childColumn)
    (parentFoundColumn : parent.columns[parentPosition]? = some parentColumn)
    (parentAffinity : parentColumn.affinity = .text) (childAffinity : childColumn.affinity = .text) :
    link.LookupScanConsistent child parent (.columns [(childPosition, parentPosition)]) := by
  intro parentRow childRow _ childStored _
  have form := childStored.getD childFound
  rw [childAffinity] at form
  have stored : Value.store .text (childRow.values.getD childPosition .null) =
      childRow.values.getD childPosition .null := form.normalized (by decide)
  simp only [List.getD_eq_getElem?_getD] at stored
  simp [childMatches, parentCell, childFound, parentFoundColumn, parentAffinity, childAffinity,
    comparisonAffinity_nonnumeric numericAffinity_text numericAffinity_text, numericAffinity_text, Resolved.comparisonOperands_blob, parentFound_eq, childValues_eq, childPositions_eq,
    indexHolds_eq, indexAffinity_eq, stored]

/-! Lookup changes when a fresh parent row is appended. -/

/-- For every key and child values, ordinary lookup in appended parent rows is the
disjunction of lookup in each list. Proof sketch: lookup is a list existential. -/
theorem parentFound_append (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink)
    (values : List Value) (first rest : List Row) :
    parentFound parent key link values (first ++ rest) none =
      (parentFound parent key link values first none || parentFound parent key link values rest none) := by
  rw [parentFound_any parent key link values (first ++ rest), List.any_append]
  rw [← parentFound_any parent key link values first, ← parentFound_any parent key link values rest]

/-- For every located mapping, a parent scan that matches a child row implies that
none of the selected child values is NULL. The supplied key must equal the located key.
Proof sketch: each selected pair has a successful comparison, and no comparison accepts NULL. -/
theorem childMatches_not_null (child parent : CatalogTable) (link : ForeignKeyLink) (key : ParentKey)
    (position : Nat) (located : link.parent = .located position key) (parentRow childRow : Row)
    (matched : childMatches child parent link key parentRow childRow = true) :
    link.hasNull childRow.values = false := by
  simp only [ForeignKeyLink.hasNull_eq, located, childValues_eq, List.any_map, List.any_eq_false]
  intro selected member
  obtain ⟨index, below, atIndex⟩ := List.mem_iff_getElem.mp member
  have compared := List.all_eq_true.mp matched (selected, index) (by
    apply List.mem_iff_getElem.mpr
    refine ⟨index, by simpa using below, ?_⟩
    simp [List.getElem_zipIdx, atIndex])
  dsimp only at compared
  intro null
  have nullCell : childRow.values.getD selected .null = .null := by simpa using null
  simp only [nullCell, LiteralData.keyCellsEqual_iff] at compared
  apply compared.1.2
  have rightNull (affinity : Option Affinity) (left : Value) :
      (Resolved.comparisonOperands affinity left .null).2 = .null := by
    have same := (Resolved.comparisonOperands_isNull affinity left .null).2
    cases h : (Resolved.comparisonOperands affinity left .null).2 <;> rw [h] at same <;> first | rfl | contradiction
  exact rightNull _ _

/-- For every aligned present parent and link to it, appending a parent row makes
a child satisfied exactly when it was satisfied before or finds the new row.
Proof sketch: the unchanged catalog and {name}`parentFound_append` give the disjunction. -/
theorem ForeignKeyLink.satisfied_append_parent {database : Database} {position : Nat} {parent : Table}
    (present : database.table position = some parent) (aligned : position < database.rows.length)
    (link : ForeignKeyLink) (key : ParentKey) (located : link.parent = .located position key)
    (new row : Row) :
    link.satisfied (database.setRows position (parent.rows ++ [new])) row =
      (link.satisfied database row || parentFound parent.shape key link row.values [new] none) := by
  have atShape : database.catalog.tableAt position = some parent.shape := by
    obtain ⟨shape, atShape, same⟩ := Option.map_eq_some_iff.mp ((Database.table_eq _ _).symm.trans present)
    subst parent
    exact atShape
  simp only [ForeignKeyLink.satisfied_eq, located,
    Database.setRows_catalog,
    atShape, Database.rowsAt_eq, Database.table_setRows _ present aligned, present,
    Option.map_some, Option.getD_some, parentFound_append]
  exact (Bool.or_assoc ..).symm

/-- For every aligned present parent, located link and stored new parent/child rows
with consistent lookup and scan comparisons, a child is unsatisfied after append exactly
when it was unsatisfied before and the new parent does not scan it.
Proof sketch: negate {name}`ForeignKeyLink.satisfied_append_parent` and use consistency. -/
theorem ForeignKeyLink.unsatisfied_append_parent {database : Database} {position : Nat} {parent : Table}
    (present : database.table position = some parent) (aligned : position < database.rows.length)
    (link : ForeignKeyLink) (key : ParentKey) (located : link.parent = .located position key)
    (child : CatalogTable) (new row : Row) (newStored : new.Stored parent.shape.columns)
    (childStored : row.Stored child.columns) (consistent : link.LookupScanConsistent child parent.shape key) :
    (!link.satisfied (database.setRows position (parent.rows ++ [new])) row) =
      (!link.satisfied database row && !childMatches child parent.shape link key new row) := by
  rw [ForeignKeyLink.satisfied_append_parent present aligned link key located new row]
  cases null : link.hasNull row.values with
  | true => simp [ForeignKeyLink.satisfied_eq, null]
  | false =>
    rw [consistent new row newStored childStored null]
    exact Bool.not_or ..

/-- For every stored child matched by a fresh parent scan, if lookup and scan agree
and the enlarged parent table has distinct rowids and the selected unique key, that child
was unsatisfied before append. Proof sketch: a match is non-NULL and finds the new parent;
{name}`parentFound_fresh_no_old` excludes an old match. -/
theorem ForeignKeyLink.matching_new_parent_unsatisfied {database : Database} {position : Nat} {parent : Table}
    (present : database.table position = some parent) (link : ForeignKeyLink) (key : ParentKey)
    (located : link.parent = .located position key) (child : CatalogTable) (new row : Row)
    (newStored : new.Stored parent.shape.columns) (childStored : row.Stored child.columns)
    (consistent : link.LookupScanConsistent child parent.shape key) (keys : List UniqueKey)
    (unique : ({parent with rows := parent.rows ++ [new]} : Table).KeysUnique keys)
    (distinct : ({parent with rows := parent.rows ++ [new]} : Table).RowidsDistinct)
    (selectedUnique : ∀ pairs, key = .columns pairs → UniqueKey.ofColumns parent.shape.columns (pairs.map Prod.snd) ∈ keys)
    (matched : childMatches child parent.shape link key new row = true) :
    link.satisfied database row = false := by
  have null := childMatches_not_null child parent.shape link key position located new row matched
  have found : parentFound parent.shape key link row.values [new] none = true := by
    rw [consistent new row newStored childStored null] at matched
    exact matched
  have absent := parentFound_fresh_no_old parent.shape link key row.values parent.rows new keys unique distinct selectedUnique found
  have atShape : database.catalog.tableAt position = some parent.shape := by
    obtain ⟨shape, atShape, same⟩ := Option.map_eq_some_iff.mp ((Database.table_eq _ _).symm.trans present)
    subst parent
    exact atShape
  simpa only [ForeignKeyLink.satisfied_eq, null, Bool.false_or, located, atShape,
    Database.rowsAt_eq, present, Option.map_some, Option.getD_some] using absent

/-! A deleted parent can invalidate a lookup only through a matching child scan, under the explicit comparison premise. -/

/-- For every located link and stored child row, an unsatisfied reference after deleting
a present parent row was already unsatisfied or matches that old row in the child scan.
The parent has stored rows and distinct rowids; row storage is aligned; lookup and scan
comparisons agree for all stored row pairs. Proof sketch: a lost lookup must have used the
removed row, and comparison consistency turns that witness into a scan match. -/
theorem ForeignKeyLink.unsatisfied_remove_parent {database : Database} {position : Nat} {parent : Table}
    (present : database.table position = some parent) (aligned : position < database.rows.length)
    (distinct : parent.RowidsDistinct) (stored : parent.RowsStored)
    (old : Row) (member : old ∈ parent.rows) (link : ForeignKeyLink) (key : ParentKey)
    (located : link.parent = .located position key) (child : CatalogTable) (row : Row)
    (childStored : row.Stored child.columns) (consistent : link.LookupScanConsistent child parent.shape key)
    (failed : link.satisfied (database.setRows position (parent.rows.filter (·.rowid != old.rowid))) row = false) :
    link.satisfied database row = false ∨ childMatches child parent.shape link key old row = true := by
  by_cases before : link.satisfied database row = true
  · have null : link.hasNull row.values = false := by
      cases null : link.hasNull row.values with
      | false => rfl
      | true => simp [ForeignKeyLink.satisfied_eq, null] at failed
    have atShape := Database.tableAt_of_table present
    have oldRows : database.rowsAt position = parent.rows := by simp [Database.rowsAt_eq, present]
    have newRows : (database.setRows position (parent.rows.filter (·.rowid != old.rowid))).rowsAt position =
        parent.rows.filter (·.rowid != old.rowid) := by
      simp only [Database.rowsAt_eq, Database.table_setRows _ present aligned, Option.map_some, Option.getD_some]
    have foundBefore : parentFound parent.shape key link row.values parent.rows none = true := by
      simpa only [ForeignKeyLink.satisfied_eq, located, null, Bool.false_or, atShape, oldRows] using before
    have foundAfter : parentFound parent.shape key link row.values
        (parent.rows.filter (·.rowid != old.rowid)) none = false := by
      simpa only [ForeignKeyLink.satisfied_eq, located, null, Bool.false_or, newRows,
        Database.setRows_catalog,
        atShape] using failed
    have lost := parentFound_remove_split parent.shape key link row.values parent.rows old
      (fun candidate inside equal => distinct.row_eq inside member equal) foundBefore
    rcases lost with kept | removed
    · rw [foundAfter] at kept
      contradiction
    · apply Or.inr
      rw [consistent old row ((Table.RowsStored_iff_forall _).mp stored old member) childStored null]
      exact removed
  · exact .inl (Bool.eq_false_iff.mpr before)

/-! Conditions connecting the self-parent shortcut to ordinary parent lookup. -/

/-- For every pair of conflicting BINARY key cells, the cells conflict under every
built-in collation. Proof sketch: keep non-NULLness and apply
{name}`Collation.compare_eq_of_binary`. -/
theorem LiteralData.keyCellsEqual_of_binary {first second : Value}
    (equal : keyCellsEqual first second = true) (collation : Collation) :
    keyCellsEqual first second collation = true := by
  simp only [keyCellsEqual_iff] at equal ⊢
  exact ⟨equal.1, Collation.compare_eq_of_binary ((Collation.binary_compare_eq _ _).symm.trans equal.2) collation⟩

/-- For this link, parent definition and key, every row stored under that definition
which the self-parent shortcut accepts is also found by the ordinary singleton lookup.
Rows rejected by the shortcut impose no requirement. This compares two ways of reading
the same future row; it does not assert a parent exists in any database. -/
def ForeignKeyLink.SelfLookupSound (link : ForeignKeyLink) (parent : CatalogTable) (key : ParentKey) : Prop :=
  ∀ row, row.Stored parent.columns → parentFound parent key link row.values [] (some row) = true →
    parentFound parent key link row.values [row] none = true

/-- For every link and parent definition, the self-parent shortcut for a rowid key
implies the ordinary lookup in that row. Proof sketch: both compare the same rowid. -/
theorem ForeignKeyLink.selfLookupSound_rowid (link : ForeignKeyLink) (parent : CatalogTable) :
    link.SelfLookupSound parent .rowid := by
  intro row _ found
  simpa only [parentFound_eq, List.any_nil, List.any_cons, Bool.or_false, Option.any_some,
    Option.any_none, Bool.false_or] using found

/-- The self shortcut implies lookup if each selected non-NULL child
value compares equal under BINARY to its index conversion. Proof sketch:
compose the reversed shortcut equality with that comparison and then
extend to the parent collation. -/
private theorem sound_of_equal_keys (link : ForeignKeyLink) (parent : CatalogTable)
    (pairs : List (Nat × Nat))
    (normalized : ∀ (row : Row), row.Stored parent.columns → ∀ pair ∈ pairs,
      ∃ column, parent.columns[pair.2]? = some column ∧
        ∀ v, v = row.values.getD pair.1 .null → v ≠ .null →
          LiteralData.keyCellsEqual v (Value.store (indexAffinity column) v) = true) :
    link.SelfLookupSound parent (.columns pairs) := by
  intro row stored self
  simp only [parentFound_eq, Option.any_some, List.any_nil, Bool.or_false] at self
  simp only [childValues_eq, childPositions_eq, List.map_map, ← List.map_prod_left_eq_zip, List.all_map,
    List.all_eq_true] at self
  simp only [parentFound_eq, Option.any_none, Bool.false_or, List.any_cons, List.any_nil, Bool.or_false]
  rw [indexHolds_childValues, List.all_eq_true]
  intro pair member
  obtain ⟨column, present, kept⟩ := normalized row stored pair member
  simp only [present]
  have equal := self pair member
  have presentValue := ((LiteralData.keyCellsEqual_iff _ _ _).mp equal).1.1
  exact LiteralData.keyCellsEqual_of_binary (LiteralData.keyCellsEqual_trans
    (LiteralData.keyCellsEqual_symm equal) (kept _ rfl presentValue)) _

/-- For every column mapping, the self-parent shortcut is sound if, for every stored
row and selected pair, the parent column exists and its index affinity leaves the child
cell unchanged. Empty mappings impose no per-column premise. Proof sketch: reverse each
BINARY equality, extend it to the parent collation, and remove the stated affinity conversion. -/
theorem ForeignKeyLink.selfLookupSound_columns (link : ForeignKeyLink) (parent : CatalogTable)
    (pairs : List (Nat × Nat))
    (normalized : ∀ (row : Row), row.Stored parent.columns → ∀ pair ∈ pairs,
      ∃ column, parent.columns[pair.2]? = some column ∧
        Value.store (indexAffinity column) (row.values.getD pair.1 .null) = row.values.getD pair.1 .null) :
    link.SelfLookupSound parent (.columns pairs) := by
  apply sound_of_equal_keys link parent pairs
  intro row stored pair member
  obtain ⟨column, found, kept⟩ := normalized row stored pair member
  refine ⟨column, found, ?_⟩
  rintro v rfl nonnull
  rw [kept, LiteralData.keyCellsEqual_iff]
  exact ⟨⟨nonnull, nonnull⟩, Std.ReflCmp.compare_self (cmp := Collation.binary.compare)⟩

/-- For every mapping whose selected parent columns exist and have BLOB affinity,
the self-parent shortcut is sound for every stored row, under any built-in collation.
Proof sketch: BLOB index affinity leaves every selected child value unchanged. -/
theorem ForeignKeyLink.selfLookupSound_blob (link : ForeignKeyLink) (parent : CatalogTable)
    (pairs : List (Nat × Nat))
    (columns : ∀ pair ∈ pairs, ∃ column, parent.columns[pair.2]? = some column ∧ column.affinity = .blob) :
    link.SelfLookupSound parent (.columns pairs) := by
  apply link.selfLookupSound_columns parent pairs
  intro row _ pair member
  obtain ⟨column, present, affinity⟩ := columns pair member
  exact ⟨column, present, by simp [indexAffinity_eq, affinity, numericAffinity_blob, Value.store_blob]⟩

/-- For every mapping whose child and parent columns exist, if each parent index
affinity equals its child column affinity, the self-parent shortcut is sound for every
stored row. For example, this covers TEXT-to-TEXT and NUMERIC-to-NUMERIC mappings.
Proof sketch: a normalized child is unchanged. For a REAL in a NUMERIC column,
{name}`Resolved.integerAffinity_compare` gives BINARY equality after conversion. -/
theorem ForeignKeyLink.selfLookupSound_stored (link : ForeignKeyLink) (parent : CatalogTable)
    (pairs : List (Nat × Nat))
    (columns : ∀ pair ∈ pairs, ∃ childColumn parentColumn,
      parent.columns[pair.1]? = some childColumn ∧ parent.columns[pair.2]? = some parentColumn ∧
        indexAffinity parentColumn = childColumn.affinity) :
    link.SelfLookupSound parent (.columns pairs) := by
  apply sound_of_equal_keys link parent pairs
  intro row stored pair member
  obtain ⟨childColumn, parentColumn, childAt, parentAt, affinity⟩ := columns pair member
  refine ⟨parentColumn, parentAt, ?_⟩
  intro v hv nonnull
  have h := stored.getD childAt
  rw [← hv] at h
  rw [affinity, LiteralData.keyCellsEqual_iff, Collation.binary_compare_eq]
  rcases h with normalized | ⟨numeric, bits, rfl⟩
  · change Value.store childColumn.affinity v = v at normalized
    rw [normalized]
    exact ⟨⟨nonnull, nonnull⟩, Std.ReflCmp.compare_self (cmp := Value.compare)⟩
  · rw [numeric, Resolved.store_numeric_real]
    refine ⟨⟨nonnull, ?_⟩, Resolved.integerAffinity_compare bits⟩
    intro null
    have present := Resolved.integerAffinity_isNull bits
    change integerAffinity bits = .null at null
    rw [null] at present
    contradiction

/-- For every key, child values, stored rows and proposed self row, lookup with that
self row is the disjunction of the self shortcut and ordinary lookup in the stored rows.
Proof sketch: split the key and the rowid conversion cases. -/
theorem parentFound_split_self (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink)
    (values : List Value) (rows : List Row) (row : Row) :
    parentFound parent key link values rows (some row) =
      (parentFound parent key link values [] (some row) || parentFound parent key link values rows none) := by
  cases key with
  | columns pairs => simp [parentFound_eq]
  | rowid =>
    simp only [parentFound_eq]
    split <;> simp

end Belay.Sqlite.Model
