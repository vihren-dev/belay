module

public import Belay.Sqlite.Model.Catalog.ParentMapLaws
public import Belay.Sqlite.Model.Query.Calm.RowChecks
import Belay.Sqlite.Model.Catalog.ParentChildLaws -- shake: keep (Verso reference to Catalog.parentLink_children)
import Belay.Sqlite.Model.Expressions.InProbeLaws
import Belay.Sqlite.Model.Expressions.RowwiseLaws
import all Belay.Sqlite.Model.Query.Calm.RowChecks

public section

set_option doc.verso true

/-! Whether a child row has its parent when the child columns of the key move (ADR 0019, D4). A drop of a column
of the child table moves the child columns of its foreign keys and removes a cell from each row of the child.
A key that does not name the column finds the same parent rows by the same cells, so the row has its parent
exactly when it had before. -/

namespace Belay.Sqlite.Model

/-- For every parent table, pairs, values, row and function: the lookup of a parent row by the pairs with moved
child positions is the lookup by the pairs. Proof sketch: the lookup reads the parent column of each pair only,
not the child position. -/
theorem indexHolds_mapChildren (parent : CatalogTable) (pairs : List (Nat × Nat)) (values : List Value)
    (row : Row) (move : Nat → Nat) :
    indexHolds parent (pairs.map fun pair => (move pair.1, pair.2)) values row = indexHolds parent pairs values row := by
  unfold indexHolds
  rw [List.zip_map_left, List.all_map]
  rfl

/-- For every two links, function, parent key and two value lists: if the child columns of the second link are those
of the first, moved by the function; every position that the key selects for the first link is a child column of
that link; and the cells of the second list at the moved child columns are the cells of the first list at the child
columns; then the values that the moved parent key selects for the second link are the values that the parent key
selects for the first. Proof sketch: each selected position is a column of the key
({name}`Catalog.parentLink_children`) and moves to the position of the same cell. -/
theorem childValues_mapChildren {link moved : ForeignKeyLink} {move : Nat → Nat} {found : ParentKey}
    (columns : moved.key.columns = link.key.columns.map move)
    (inside : ∀ child ∈ childPositions link found, child ∈ link.key.columns) {old new : List Value}
    (cells : ∀ child ∈ link.key.columns, new.getD (move child) .null = old.getD child .null) :
    childValues moved (found.mapChildren move) new = childValues link found old := by
  unfold childValues
  rw [childPositions_mapChildren found columns, List.map_map]
  apply List.map_congr_left
  intro child member
  exact cells child (inside child member)

/-- For every parent table, key, links, values, rows and function: the lookup of a parent row for the moved key and
the moved values is the lookup for the key and the values, when the values that the keys select are the same.
Proof sketch: the lookup reads the child values it selects and, for a key of columns, the parent column of each
pair ({name}`indexHolds_mapChildren`). -/
theorem parentFound_mapChildren (parent : CatalogTable) (found : ParentKey) (link moved : ForeignKeyLink)
    (move : Nat → Nat) (old new : List Value) (rows : List Row)
    (same : childValues moved (found.mapChildren move) new = childValues link found old) :
    parentFound parent (found.mapChildren move) moved new rows none = parentFound parent found link old rows none := by
  unfold parentFound
  simp only [same]
  cases found with
  | rowid => rw [ParentKey.mapChildren_eq]
  | columns pairs =>
    simp only [ParentKey.mapChildren_eq, Option.any_none, Bool.false_or]
    congr 1
    funext row
    exact indexHolds_mapChildren parent pairs _ row move

/-- For every databases, links and rows: if the child columns of the second link are those of the first, moved, the
second link finds the first link's parent with moved child positions, the cells of the second row at the moved
columns are the cells of the first row, and every parent that the first link locates has the same table and the same
rows in both databases, and every position that the key of the first link selects for a located parent is a child
column of that link, then the second row satisfies the second link exactly when the first row satisfies the first.
Proof sketch: the NULL test and the parent lookup read the same values ({name}`childValues_mapChildren`,
{name}`parentFound_mapChildren`) in the same parent. -/
theorem ForeignKeyLink.satisfied_mapChildren {old new : Database} {link moved : ForeignKeyLink} {oldRow newRow : Row}
    {move : Nat → Nat} (columns : moved.key.columns = link.key.columns.map move)
    (parent : moved.parent = link.parent.mapChildren move)
    (cells : ∀ child ∈ link.key.columns, newRow.values.getD (move child) .null = oldRow.values.getD child .null)
    (inside : ∀ place found, link.parent = .located place found → ∀ child ∈ childPositions link found, child ∈ link.key.columns)
    (same_parent : ∀ place found, link.parent = .located place found →
      new.catalog.tableAt place = old.catalog.tableAt place ∧ new.rowsAt place = old.rowsAt place) :
    moved.satisfied new newRow = link.satisfied old oldRow := by
  unfold ForeignKeyLink.satisfied ForeignKeyLink.hasNull
  rw [parent]
  cases located : link.parent with
  | located place found =>
    have values := childValues_mapChildren (found := found) columns (inside place found located) cells
    simp only [ParentLink.mapChildren_eq, values]
    congr 1
    obtain ⟨sameTable, sameRows⟩ := same_parent place found located
    rw [sameTable, sameRows]
    cases old.catalog.tableAt place with
    | none => rfl
    | some shape => exact parentFound_mapChildren shape found link moved move _ _ _ values
  | mismatch place | missing =>
    all_goals
      simp only [ParentLink.mapChildren_eq, columns, List.any_map]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor <;> rintro ⟨child, member, held⟩ <;> refine ⟨child, member, ?_⟩ <;>
        have cell := cells child member <;> rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at cell <;>
        simpa [cell] using held

/-! The data read by a foreign-key lookup, for frame and schema-change proofs. -/

/-- For any link, key and cells, the selected positions read missing cells as NULL. Proof
sketch: unfold {name}`childValues`. -/
theorem childValues_eq (link : ForeignKeyLink) (key : ParentKey) (values : List Value) :
    childValues link key values =
      (childPositions link key).map (values.getD · .null) := by rfl

/-- For any link and cells, the NULL test uses selected positions for a located parent and
declared positions otherwise. Proof sketch: unfold {name}`ForeignKeyLink.hasNull`. -/
theorem ForeignKeyLink.hasNull_eq (link : ForeignKeyLink) (values : List Value) :
    ForeignKeyLink.hasNull link values =
      match link.parent with
      | .located _ key => (childValues link key values).any (· == .null)
      | .missing | .mismatch _ => link.key.columns.any fun position => values.getD position .null == .null := by rfl

/-- For every column, a numeric affinity becomes NUMERIC for an index lookup and other
affinities stay the same. Proof sketch: unfold {name}`indexAffinity`. -/
theorem indexAffinity_eq (column : CatalogColumn) :
    indexAffinity column =
      if numericAffinity column.affinity then .numeric else column.affinity := by rfl

/-- For every parent, pairs, values and row, the lookup compares each paired cell using the
parent affinity and collation. Proof sketch: unfold {name}`indexHolds`. -/
theorem indexHolds_eq (parent : CatalogTable) (pairs : List (Nat × Nat)) (values : List Value) (row : Row) :
    indexHolds parent pairs values row =
      (pairs.zip values).all fun ((_, position), value) => match parent.columns[position]? with
        | none => false
        | some column => LiteralData.keyCellsEqual (row.values.getD position .null) (Value.store (indexAffinity column) value)
            column.collation := by rfl

/-- For every lookup, the rowid case compares a single integer and the index case checks the
self row or a stored parent row. Proof sketch: unfold {name}`parentFound`. -/
theorem parentFound_eq (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink) (values : List Value)
    (rows : List Row) (itself : Option Row) :
    parentFound parent key link values rows itself =
      let keyed := childValues link key values
      match key with
      | .rowid => match keyed.map numericStore with
        | [.integer rowid] => itself.any (·.rowid == rowid) || rows.any (·.rowid == rowid)
        | [] | [.null] | [.real _] | [.text _] | [.blob _] | _ :: _ :: _ => false
      | .columns pairs =>
        itself.any (fun row => (pairs.zip keyed).all fun ((_, position), value) =>
          LiteralData.keyCellsEqual value (row.values.getD position .null)) ||
        rows.any (indexHolds parent pairs keyed) := by rfl

/-- For every database and position, a missing table contributes no rows and a present table
contributes its stored rows. Proof sketch: unfold {name}`Database.rowsAt`. -/
theorem Database.rowsAt_eq (database : Database) (position : Nat) :
    Database.rowsAt database position =
      ((database.table position).map (·.rows) |>.getD []) := by rfl

/-- For every database, link and row, satisfaction requires a NULL key cell or a successful
lookup in a located parent. Proof sketch: unfold {name}`ForeignKeyLink.satisfied`. -/
theorem ForeignKeyLink.satisfied_eq (database : Database) (link : ForeignKeyLink) (row : Row) :
    ForeignKeyLink.satisfied database link row =
      (link.hasNull row.values || match link.parent with
        | .located parent key => match database.catalog.tableAt parent with
          | some shape => parentFound shape key link row.values (database.rowsAt parent) none
          | none => false
        | .mismatch _ | .missing => false) := by rfl

/-- For every parent lookup without a skipped row, finding a parent in a list is exactly
finding it in at least one singleton list. This splits a lookup across a physical deletion.
Proof sketch: both rowid and column lookups use the same list existential. -/
theorem parentFound_any (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink)
    (values : List Value) (rows : List Row) :
    parentFound parent key link values rows none =
      rows.any (fun row => parentFound parent key link values [row] none) := by
  cases key with
  | rowid =>
    simp only [parentFound]
    split <;> simp
  | columns pairs => simp [parentFound]

/-- For every successful parent lookup, removing all rows with the old rowid either leaves
a successful lookup or the old row alone satisfies it. The identity premise says every row
with that rowid equals the old row. Proof sketch: the original witness is kept or removed. -/
theorem parentFound_remove_split (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink)
    (values : List Value) (rows : List Row) (old : Row)
    (identity : ∀ candidate ∈ rows, candidate.rowid = old.rowid → candidate = old)
    (found : parentFound parent key link values rows none = true) :
    parentFound parent key link values (rows.filter (·.rowid != old.rowid)) none = true ∨
      parentFound parent key link values [old] none = true := by
  rw [parentFound_any] at found
  obtain ⟨candidate, member, foundParent⟩ := List.any_eq_true.mp found
  by_cases same : candidate.rowid = old.rowid
  · exact .inr (identity candidate member same ▸ foundParent)
  · apply Or.inl
    rw [parentFound_any]
    exact List.any_eq_true.mpr ⟨candidate, List.mem_filter.mpr ⟨member, by simp [same]⟩, foundParent⟩

/-- For every database, link and row, if the link uses that catalog's selection, substituting
its selected mapping leaves satisfaction unchanged. Proof sketch: identify the replaced field. -/
theorem ForeignKeyMapping.selected_satisfied (database : Database) (link : ForeignKeyLink) (row : Row)
    (selected : link.parent = database.catalog.parentLink link.key) :
    (database.catalog.foreignKeyMapping.link link.child link.key).satisfied database row =
      link.satisfied database row := by
  cases link
  simp only [ForeignKeyMapping.link_eq, Catalog.foreignKeyMapping_parent] at *
  subst selected
  rfl

/-- For every catalog-selected link and values, a NULL found by its selected child
projection also occurs among the declared child columns. This includes repeated parent
columns. Proof sketch: each selected position belongs to the declared child columns. -/
theorem ForeignKeyLink.hasNull_declared {catalog : Catalog} {link : ForeignKeyLink} {values : List Value}
    (selected : link.parent = catalog.parentLink link.key) (nullable : link.hasNull values = true) :
    link.key.columns.any (fun position => values.getD position .null == .null) = true := by
  cases choice : link.parent with
  | missing | mismatch => simpa only [ForeignKeyLink.hasNull, choice] using nullable
  | located parent key =>
    simp only [ForeignKeyLink.hasNull, choice, childValues, List.any_map, Function.comp_def, List.any_eq_true] at nullable
    obtain ⟨position, member, empty⟩ := nullable
    exact List.any_eq_true.mpr ⟨position, Catalog.parentLink_child_mem selected choice member, empty⟩

/-- For every link located at an empty parent and every satisfying child row, the selected
child projection contains NULL. The parent definition may be absent. Proof sketch: an
empty parent provides no matching row, so only the NULL branch can satisfy the link. -/
theorem ForeignKeyLink.hasNull_of_empty_parent {database : Database} {link : ForeignKeyLink} {row : Row}
    {parent : Nat} {key : ParentKey} (located : link.parent = .located parent key)
    (empty : database.rowsAt parent = []) (holds : link.satisfied database row = true) :
    link.hasNull row.values = true := by
  simp only [ForeignKeyLink.satisfied, located, empty] at holds
  cases found : database.catalog.tableAt parent with
  | none => simpa only [found, Bool.or_false] using holds
  | some shape =>
    simp only [found] at holds
    cases key with
    | columns pairs => simpa only [parentFound, Option.any_none, List.any_nil, Bool.or_false] using holds
    | rowid =>
      simp only [parentFound] at holds
      split at holds <;> simpa only [Option.any_none, List.any_nil, Bool.or_false] using holds

/-- For a selected link at an empty parent, every satisfying row has a declared NULL key.
Thus any next mapping with no located comparison accepts that row by its declaration fallback.
Proof sketch: emptiness forces a selected NULL; selected positions are declared positions. -/
theorem ForeignKeyLink.hasNull_unresolved_of_empty_parent {database : Database} {link next : ForeignKeyLink}
    {row : Row} {parent : Nat} {comparison : ParentKey}
    (selected : link.parent = database.catalog.parentLink link.key)
    (located : link.parent = .located parent comparison) (empty : database.rowsAt parent = [])
    (holds : link.satisfied database row = true) (sameKey : next.key = link.key)
    (unresolved : ∀ position key, next.parent ≠ .located position key) : next.hasNull row.values = true := by
  have nullable := ForeignKeyLink.hasNull_declared selected (ForeignKeyLink.hasNull_of_empty_parent located empty holds)
  cases choice : next.parent with
  | missing | mismatch => simpa only [ForeignKeyLink.hasNull, choice, sameKey] using nullable
  | located position key => exact (unresolved position key choice).elim

namespace LiteralData

/-- Each row passes a CHECK constraint exactly when its condition evaluates to NULL
or a true value in the plain context at time zero. Proof sketch: unfold the check. -/
theorem checkHolds_eq (row : Row) (check : CheckConstraint) :
    checkHolds row check =
      let value := check.condition.eval (.plain 0) row.values
      value.isNull || Resolved.truthy value := by rfl

/-- For every row, a column term reads the cell at its position. An expression term
evaluates in the plain context at time zero. Proof sketch: inspect the term. -/
theorem termValue_eq (row : Row) (term : KeyTerm) :
    termValue row term = match term with
      | .column position => row.values[position]?
      | .expression value => some (value.eval (.plain 0) row.values) := by cases term <;> rfl

/-- For every row, an unfiltered key applies. A filtered key applies when its filter
tests true in the plain context at time zero. Proof sketch: unfold the filter test. -/
theorem keyApplies_eq (key : UniqueKey) (row : Row) :
    keyApplies key row = match key.filter with
      | none => true
      | some filter => Resolved.truthy (filter.eval (.plain 0) row.values) := by rfl

/-- For every table shape and row, the check succeeds exactly when each
declared CHECK accepts that row. Proof sketch: unfold the list check. -/
theorem checksHold_eq (shape : CatalogTable) (row : Row) :
    checksHold shape row = shape.allChecks.all (checkHolds row) := by rfl

/-- For every two values and collation: if they conflict as key cells ({name}`keyCellsEqual`),
they conflict in the other order. Proof sketch: the comparison of a collation is oriented
({lit}`Std.OrientedCmp`). -/
theorem keyCellsEqual_symm {first second : Value} {collation : Collation}
    (equal : keyCellsEqual first second collation = true) : keyCellsEqual second first collation = true := by
  simp only [keyCellsEqual, Bool.and_eq_true, beq_iff_eq] at equal ⊢
  exact ⟨⟨equal.1.2, equal.1.1⟩, Std.OrientedCmp.eq_symm equal.2⟩

/-- For every three values and collation: if the first conflicts with the second and the second
with the third as key cells ({name}`keyCellsEqual`), the first conflicts with the third. Proof sketch: the comparison of a collation is transitive
({lit}`Std.TransCmp`). -/
theorem keyCellsEqual_trans {first second third : Value} {collation : Collation}
    (left : keyCellsEqual first second collation = true) (right : keyCellsEqual second third collation = true) :
    keyCellsEqual first third collation = true := by
  simp only [keyCellsEqual, Bool.and_eq_true, beq_iff_eq] at left right ⊢
  exact ⟨⟨left.1.1, right.1.2⟩, Std.TransCmp.eq_trans left.2 right.2⟩

/-- Two cells conflict under a collation exactly when both are non-NULL and
compare as equal. Proof sketch: split the Boolean conjunction and translate
Boolean equality to equality. -/
theorem keyCellsEqual_iff (first second : Value) (collation : Collation) :
    keyCellsEqual first second collation = true ↔
      (first ≠ .null ∧ second ≠ .null) ∧ collation.compare first second = .eq := by
  simp only [keyCellsEqual, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]

end LiteralData

namespace Resolved

/-- For every affinity of the comparison, collation, two cells and a value: if, when the comparison
has an affinity, each cell is in the stored form of that affinity ({name}`LiteralData.storedForm`; with no
affinity nothing is required of the cells), and the comparison {lit}`cell = value` is true for both cells
({name}`comparisonOperands`, {name}`truthy`), then the two cells conflict as key cells
({name}`LiteralData.keyCellsEqual`) under the collation. Proof sketch: each cell is not NULL and equal to the probe of
the value ({name}`cell_eq_probe`); equality under a collation is symmetric and transitive. -/
theorem keyCellsEqual_of_accepted {affinity : Option Affinity} {collation : Collation} {first second value : Value}
    (firstStored : ∀ column, affinity = some column → LiteralData.storedForm column first = true)
    (secondStored : ∀ column, affinity = some column → LiteralData.storedForm column second = true)
    (firstAccepted : truthy (Comparison.eq.apply (comparisonOperands affinity first value).1
      (comparisonOperands affinity first value).2 collation) = true)
    (secondAccepted : truthy (Comparison.eq.apply (comparisonOperands affinity second value).1
      (comparisonOperands affinity second value).2 collation) = true) :
    LiteralData.keyCellsEqual first second collation = true := by
  obtain ⟨firstPresent, firstEqual⟩ := cell_eq_probe firstStored firstAccepted
  obtain ⟨secondPresent, secondEqual⟩ := cell_eq_probe secondStored secondAccepted
  rw [LiteralData.keyCellsEqual_iff]
  exact ⟨⟨firstPresent, secondPresent⟩, Std.TransCmp.eq_trans firstEqual (Std.OrientedCmp.eq_symm secondEqual)⟩

end Resolved

end Belay.Sqlite.Model
