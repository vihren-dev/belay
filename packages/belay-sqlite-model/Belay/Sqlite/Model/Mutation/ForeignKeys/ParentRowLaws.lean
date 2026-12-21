module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Mutation.Writes.UpsertExecution
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Resolution.Exec
import Belay.Sqlite.Model.Catalog.KeyReadLaws
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.ParentMapLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Resolution.Write.ParentLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import all Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

public section

set_option doc.verso true

/-! A unique parent key prevents two parent rows from satisfying one child lookup. -/

namespace Belay.Sqlite.Model

/-- For every selected column mapping, child values and parent row, the index lookup
is the conjunction of the comparisons for those pairs, including duplicates.
Proof sketch: zip the mapped projection back to its original pairs. -/
theorem indexHolds_childValues (parent : CatalogTable) (link : ForeignKeyLink)
    (pairs : List (Nat × Nat)) (values : List Value) (row : Row) :
    indexHolds parent pairs (childValues link (.columns pairs) values) row =
      pairs.all (fun (child, position) => match parent.columns[position]? with
        | none => false
        | some column => LiteralData.keyCellsEqual (row.values.getD position .null)
            (Value.store (indexAffinity column) (values.getD child .null)) column.collation) := by
  simp only [indexHolds_eq, childValues_eq, childPositions_eq, List.map_map, ← List.map_prod_left_eq_zip, List.all_map]
  rfl

/-- For every column mapping and two parent rows found by the same child values,
the rows conflict on the corresponding ordinary unique key. Missing parent columns
cannot satisfy a lookup. Proof sketch: each cell comparison is symmetric and transitive;
its non-NULL cells supply the values required by {name}`LiteralData.keyEqual_iff`. -/
theorem indexHolds_shared_keyEqual (parent : CatalogTable) (link : ForeignKeyLink)
    (pairs : List (Nat × Nat)) (values : List Value) (first second : Row)
    (left : indexHolds parent pairs (childValues link (.columns pairs) values) first = true)
    (right : indexHolds parent pairs (childValues link (.columns pairs) values) second = true) :
    LiteralData.keyEqual (UniqueKey.ofColumns parent.columns (pairs.map Prod.snd)) first second = true := by
  rw [indexHolds_childValues, List.all_eq_true] at left right
  rw [LiteralData.keyEqual_iff]
  simp only [LiteralData.keyApplies_eq, UniqueKey.ofColumns_eq]
  refine ⟨trivial, trivial, ?_⟩
  intro term member
  simp only [List.mem_map] at member
  obtain ⟨position, ⟨pair, inside, atPosition⟩, atTerm⟩ := member
  subst position
  subst term
  have a := left pair inside
  have b := right pair inside
  cases column : parent.columns[pair.2]? with
  | none => simp [column] at a
  | some found =>
    simp only [column] at a b
    have equal := LiteralData.keyCellsEqual_trans a (LiteralData.keyCellsEqual_symm b)
    have leftNonNull : first.values.getD pair.2 .null ≠ .null := by
      exact ((LiteralData.keyCellsEqual_iff _ _ _).mp a).1.1
    have rightNonNull : second.values.getD pair.2 .null ≠ .null := by
      exact ((LiteralData.keyCellsEqual_iff _ _ _).mp b).1.1
    have leftCell : first.values[pair.2]? = some (first.values.getD pair.2 .null) := by
      rw [List.getD_eq_getElem?_getD] at leftNonNull ⊢
      cases cell : first.values[pair.2]? with
      | none => simp only [cell, Option.getD_none, ne_eq, not_true_eq_false] at leftNonNull
      | some value => simp only [Option.getD_some]
    have rightCell : second.values[pair.2]? = some (second.values.getD pair.2 .null) := by
      rw [List.getD_eq_getElem?_getD] at rightNonNull ⊢
      cases cell : second.values[pair.2]? with
      | none => simp only [cell, Option.getD_none, ne_eq, not_true_eq_false] at rightNonNull
      | some value => simp only [Option.getD_some]
    simp only [LiteralData.termValue_eq]
    exact ⟨_, _, leftCell, rightCell, by simpa [column] using equal⟩

/-- For every table with a newly appended row, if the enlarged table has distinct
rowids and unique keys, and a column mapping names one of those keys, a child that finds
the new row cannot also find an old row. A rowid mapping needs no key-membership premise.
Proof sketch: two matches contradict rowid distinctness or
{name}`indexHolds_shared_keyEqual` and uniqueness. -/
theorem parentFound_fresh_no_old (parent : CatalogTable) (link : ForeignKeyLink) (key : ParentKey)
    (values : List Value) (rows : List Row) (new : Row) (keys : List UniqueKey)
    (unique : ({shape := parent, rows := rows ++ [new]} : Table).KeysUnique keys)
    (distinct : ({shape := parent, rows := rows ++ [new]} : Table).RowidsDistinct)
    (selectedUnique : ∀ pairs, key = .columns pairs → UniqueKey.ofColumns parent.columns (pairs.map Prod.snd) ∈ keys)
    (found : parentFound parent key link values [new] none = true) :
    parentFound parent key link values rows none = false := by
  apply Bool.eq_false_iff.mpr
  intro previous
  rw [parentFound_any] at previous
  obtain ⟨old, member, matched⟩ := List.any_eq_true.mp previous
  cases key with
  | columns pairs =>
    have equal := indexHolds_shared_keyEqual parent link pairs values old new
      (by simpa [parentFound_eq] using matched) (by simpa [parentFound_eq] using found)
    have separate : LiteralData.keyEqual (UniqueKey.ofColumns parent.columns (pairs.map Prod.snd)) old new = false :=
      (unique _ (selectedUnique pairs rfl)).rel_of_mem_append member (by simp)
    rw [separate] at equal
    contradiction
  | rowid =>
    have separate : old.rowid ≠ new.rowid := by
      simp only [Table.rowidsDistinct_iff_nodup, List.map_append, List.map_singleton] at distinct
      exact distinct.rel_of_mem_append (List.mem_map.mpr ⟨old, member, rfl⟩) (by simp)
    simp only [parentFound_eq] at found matched
    split at found
    · rename_i rowid selected
      simp only [selected, Option.any_none, Bool.false_or, List.any_cons, List.any_nil,
        Bool.or_false, beq_iff_eq] at matched found
      exact separate (matched.trans found.symm)
    all_goals contradiction

/-! Equality of the child and parent cells that foreign-key comparisons read. -/

/-- Two rows agree on the cells read by a parent key: equal rowids for a rowid key,
or equal values at every selected parent column for a column key. Other cells are unrestricted.
Use this local fact when an UPDATE leaves a parent key unchanged. -/
def ParentKey.RowAgrees (key : ParentKey) (old new : Row) : Prop :=
  match key with
  | .rowid => old.rowid = new.rowid
  | .columns pairs => ∀ pair ∈ pairs, old.values.getD pair.2 .null = new.values.getD pair.2 .null

/-- For every parent definition, link and child values, two rows that agree on the
selected parent key give equal singleton lookup results. Proof sketch: each comparison reads
only the agreed rowid or selected columns. -/
theorem parentFound_congr_parent_key {key : ParentKey} {old new : Row}
    (agrees : key.RowAgrees old new) (parent : CatalogTable) (link : ForeignKeyLink) (values : List Value) :
    parentFound parent key link values [old] none = parentFound parent key link values [new] none := by
  cases key with
  | rowid =>
    simp only [ParentKey.RowAgrees] at agrees
    simp only [parentFound_eq]
    split <;> simp [agrees]
  | columns pairs =>
    simp only [parentFound_eq, Option.any_none, Bool.false_or, List.any_cons, List.any_nil, Bool.or_false]
    rw [indexHolds_childValues, indexHolds_childValues]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    apply forall_congr'
    intro pair
    apply imp_congr_right
    intro member
    rw [agrees pair member]

/-- For every lookup, equal values at all selected child positions give equal results,
with arbitrary parent rows and self shortcut. Proof sketch: the selected child-value lists coincide. -/
theorem parentFound_congr_child_values (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink)
    (values other : List Value) (rows : List Row) (itself : Option Row)
    (agrees : ∀ position ∈ childPositions link key, values.getD position .null = other.getD position .null) :
    parentFound parent key link values rows itself = parentFound parent key link other rows itself := by
  have same : childValues link key values = childValues link key other := by
    rw [childValues_eq, childValues_eq]
    apply List.map_congr_left
    exact agrees
  simp only [parentFound_eq, same]

/-- For every parent key, definition and selected-cell index, rows that agree on the
key give equal parent cells. Proof sketch: rowid equality or the selected column equality. -/
theorem parentCell_congr_parent_key {key : ParentKey} {old new : Row} (agrees : key.RowAgrees old new)
    (parent : CatalogTable) (index : Nat) : parentCell parent key old index = parentCell parent key new index := by
  cases key with
  | rowid =>
    change old.rowid = new.rowid at agrees
    simp only [parentCell, agrees]
  | columns pairs =>
    cases pairAt : pairs[index]? with
    | none => simp [parentCell, pairAt]
    | some pair =>
      simp only [parentCell, pairAt, agrees pair (List.mem_of_getElem? pairAt)]

/-- For every child scan and fixed child row, parent rows that agree on the selected
key give equal matches. Proof sketch: all parent cells used by the scan are equal. -/
theorem childMatches_congr_parent_key {key : ParentKey} {old new : Row} (agrees : key.RowAgrees old new)
    (child parent : CatalogTable) (link : ForeignKeyLink) (row : Row) :
    childMatches child parent link key old row = childMatches child parent link key new row := by
  simp only [childMatches, parentCell_congr_parent_key agrees]

/-- Two rows have equal cells at every selected child position of this link. Located
parents use their comparison projection, including repeats; missing or mismatched parents use
the declaration columns. Other cells are unrestricted. Use this for an unchanged child key. -/
def ForeignKeyLink.ChildAgrees (link : ForeignKeyLink) (old new : Row) : Prop :=
  ∀ position ∈ (match link.parent with
    | .located _ key => childPositions link key
    | .missing | .mismatch _ => link.key.columns),
    old.values.getD position .null = new.values.getD position .null

/-- For every link and two rows agreeing on its child projection, their FK NULL tests
are equal. Proof sketch: the tests read the same selected values. -/
theorem ForeignKeyLink.ChildAgrees.hasNull {link : ForeignKeyLink} {old new : Row}
    (agrees : link.ChildAgrees old new) : link.hasNull old.values = link.hasNull new.values := by
  simp only [ForeignKeyLink.hasNull_eq]
  cases selected : link.parent with
  | located position key =>
    have same : childValues link key old.values = childValues link key new.values := by
      rw [childValues_eq, childValues_eq]
      apply List.map_congr_left
      simpa only [ForeignKeyLink.ChildAgrees, selected] using agrees
    simp only [same]
  | missing | mismatch position =>
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    apply exists_congr
    intro position
    apply and_congr_right
    intro member
    rw [agrees position (by simpa [selected] using member)]

/-- For every database, link and two rows agreeing on its child projection, their
reference checks are equal. Proof sketch: both the NULL test and parent lookup read that projection. -/
theorem ForeignKeyLink.ChildAgrees.satisfied {link : ForeignKeyLink} {old new : Row}
    (agrees : link.ChildAgrees old new) (database : Database) :
    link.satisfied database old = link.satisfied database new := by
  simp only [ForeignKeyLink.satisfied_eq, agrees.hasNull]
  cases selected : link.parent with
  | missing | mismatch position => rfl
  | located position key =>
    have same : childValues link key old.values = childValues link key new.values := by
      rw [childValues_eq, childValues_eq]
      apply List.map_congr_left
      simpa only [ForeignKeyLink.ChildAgrees, selected] using agrees
    cases shapeAt : database.catalog.tableAt position <;> simp [shapeAt, parentFound_eq, same]

/-! The parent cells preserved when UPDATE skips a foreign key. -/

/-- For every selected parent key, two aliased rows agree on it when the parent-change
check is false and unmarked or absent cells agree. Each alias must belong to the primary
key. Proof sketch: column keys use their selected cells; rowid keys use the alias cell. -/
theorem Catalog.parentKey_rowAgrees {catalog : Catalog} {position : Nat} {parent : CatalogTable}
    {key : ForeignKey} {selected : ParentKey} (found : catalog.parentKey position parent key = some selected)
    (aliasPrimary : ∀ alias, parent.rowidAlias = some alias → alias ∈ parent.primaryKey)
    {changed : List Nat} (unchanged : key.parentChanged parent changed = false)
    {old new : Row} (oldAliased : old.Aliased parent.rowidAlias) (newAliased : new.Aliased parent.rowidAlias)
    (coverage : ∀ cell, cell ∉ changed ∨ parent.columns[cell]? = none →
      old.values.getD cell .null = new.values.getD cell .null) : selected.RowAgrees old new := by
  cases selected with
  | rowid =>
    obtain ⟨alias, aliasAt, absent⟩ := Catalog.parentKey_rowid_unchanged found aliasPrimary unchanged
    rw [Row.Aliased_iff] at oldAliased newAliased
    have same := coverage alias absent.symm
    simp only [List.getD_eq_getElem?_getD, oldAliased alias aliasAt, newAliased alias aliasAt,
      Option.getD_some, Value.integer.injEq] at same
    exact same
  | columns pairs =>
    intro pair member
    exact coverage pair.2 (Catalog.parentKey_columns_unchanged found member unchanged).symm

/-! The child cells preserved when UPDATE skips a foreign key. -/

/-- For every catalog-selected link and two rows, an unchanged declaration and equal
unmarked cells imply equal selected child cells. Missing or mismatched parents use the
declaration fallback. Proof sketch: every selected position belongs to the declaration. -/
theorem ForeignKeyLink.childAgrees_of_unchanged {catalog : Catalog} {link : ForeignKeyLink} {old new : Row}
    {changed : List Nat} (choice : link.parent = catalog.parentLink link.key)
    (unchanged : link.key.childChanged changed = false)
    (coverage : ∀ position ∉ changed, old.values.getD position .null = new.values.getD position .null) :
    link.ChildAgrees old new := by
  intro position member
  apply coverage
  have declared : position ∈ link.key.columns := by
    cases parent : link.parent with
    | missing | mismatch other => simpa [parent] using member
    | located other key => exact Catalog.parentLink_child_mem choice parent (by simpa [parent] using member)
  exact ForeignKey.child_unchanged unchanged declared

/-! Exact reference and violation-count frames for replacements with unchanged key cells. -/

/-- For every parent lookup and row list with distinct rowids, replacing a member row
by a row with the same parent-key cells keeps the lookup result. Proof sketch: only the unique
old row changes, and its singleton match is unchanged. -/
theorem parentFound_replace_key (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink)
    (values : List Value) (rows : List Row) (old new : Row) (distinct : (rows.map Row.rowid).Nodup)
    (member : old ∈ rows) (agrees : key.RowAgrees old new) :
    parentFound parent key link values rows none =
      parentFound parent key link values (rows.map fun row => if row.rowid == old.rowid then new else row) none := by
  rw [parentFound_any, parentFound_any, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  apply exists_congr
  intro row
  apply and_congr_right
  intro inside
  apply Bool.eq_iff_iff.mp
  dsimp only [Function.comp_def]
  split
  · rename_i equal
    have identity := Table.RowidsDistinct.row_eq (table := {shape := parent, rows})
      ((Table.rowidsDistinct_iff_nodup _).mpr distinct) inside member (beq_iff_eq.mp equal)
    subst row
    exact parentFound_congr_parent_key agrees parent link values
  · rfl

/-- For every aligned present table with distinct rowids, replacing a member row keeps
this link's check on every fixed child row if the replacement agrees on its selected parent key.
A link to another position needs no key equality. Proof sketch: use unchanged-parent lookup
at the target and the existing row frame elsewhere. -/
theorem ForeignKeyLink.satisfied_replace_parent_frame {database : Database} {position : Nat} {table : Table}
    (present : database.table position = some table) (aligned : position < database.rows.length)
    (distinct : table.RowidsDistinct) (old new : Row) (member : old ∈ table.rows)
    (link : ForeignKeyLink) (row : Row)
    (agrees : ∀ key, link.parent = .located position key → key.RowAgrees old new) :
    link.satisfied database row =
      link.satisfied (database.setRows position (LiteralData.replaceRow table old new).rows) row := by
  cases selected : link.parent with
  | missing | mismatch other => simp [ForeignKeyLink.satisfied_eq, selected]
  | located other key =>
    by_cases self : other = position
    · subst other
      have atShape : database.catalog.tableAt position = some table.shape := by
        obtain ⟨shape, atShape, equal⟩ := Option.map_eq_some_iff.mp ((Database.table_eq _ _).symm.trans present)
        subst table
        exact atShape
      simp only [ForeignKeyLink.satisfied_eq, selected,
        Database.setRows_catalog,
        atShape, Database.rowsAt_eq, Database.table_setRows _ present aligned, present, Option.map_some, Option.getD_some]
      exact congrArg (link.hasNull row.values || ·)
        (parentFound_replace_key table.shape key link row.values table.rows old new
          ((Table.rowidsDistinct_iff_nodup _).mp distinct) member (agrees key selected))
    · exact (ForeignKeyLink.satisfied_setRows_other link database position _ row (by
        intro target targetKey equal
        rw [selected] at equal
        cases equal
        exact self)).symm

/-- For every aligned present table with distinct rowids, replacing a member row keeps
the total violation count when all its child projections and all referencing parent keys agree.
No storedness, uniqueness or scan-comparison premise is needed. Proof sketch: every fixed
child's parent lookup is unchanged, and the replaced child's projection is unchanged too. -/
theorem Database.foreignKeyViolations_replace_unchanged {database : Database} {position : Nat} {table : Table}
    (present : database.table position = some table) (aligned : position < database.rows.length)
    (distinct : table.RowidsDistinct) (old new : Row) (member : old ∈ table.rows)
    (childAgrees : ∀ link ∈ childLinks database.catalog.foreignKeyLinks position, link.ChildAgrees old new)
    (parentAgrees : ∀ link ∈ database.catalog.foreignKeyLinks, ∀ key,
      link.parent = .located position key → key.RowAgrees old new) :
    (database.setRows position (LiteralData.replaceRow table old new).rows).foreignKeyViolations =
      database.foreignKeyViolations := by
  let after := database.setRows position (LiteralData.replaceRow table old new).rows
  simp only [Database.foreignKeyViolations_eq, Database.setRows_catalog]
  apply congrArg List.sum
  apply List.map_congr_left
  intro link inside
  have unchanged := fun row => ForeignKeyLink.satisfied_replace_parent_frame present aligned distinct old new member
    link row (parentAgrees link inside)
  have same : (fun row => !link.satisfied after row) = (fun row => !link.satisfied database row) := by
    funext row
    rw [unchanged row]
  change (after.rowsAt link.child).countP _ = _
  rw [same]
  by_cases self : link.child = position
  · rw [self]
    have childInside : link ∈ childLinks database.catalog.foreignKeyLinks position := by
      simp only [childLinks_eq, List.mem_reverse, List.mem_filter, self, beq_self_eq_true, and_true]
      exact inside
    simp only [after, Database.rowsAt_eq, Database.table_setRows _ present aligned, present,
      Option.map_some, Option.getD_some, LiteralData.replaceRow, List.countP_map]
    apply List.countP_congr
    intro row inRows
    dsimp only [Function.comp_def]
    split
    · rename_i equal
      have identity := distinct.row_eq inRows member (beq_iff_eq.mp equal)
      subst row
      rw [(childAgrees link childInside).satisfied database]
    · rfl
  · simp only [after, Database.rowsAt_eq, Database.table_setRows_other database _ self]

end Belay.Sqlite.Model
