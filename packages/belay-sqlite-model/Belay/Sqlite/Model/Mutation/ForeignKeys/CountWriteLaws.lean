module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
public import Belay.Sqlite.Model.Mutation.ForeignKeys.LookupLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every row predicate and member old row, removing all rows with its rowid reduces
the predicate count by at least one if the old row satisfies it, and by at least zero otherwise.
Duplicate rowids are allowed. Proof sketch: list induction isolates one removed occurrence. -/
theorem countP_remove_rowid (predicate : Row → Bool) (rows : List Row) (old : Row)
    (member : old ∈ rows) :
    (rows.filter (·.rowid != old.rowid)).countP predicate + (if predicate old then 1 else 0) ≤ rows.countP predicate := by
  induction rows with
  | nil => contradiction
  | cons first rest induction =>
    rcases List.mem_cons.mp member with same | later
    · subst first
      have smaller := (List.filter_sublist (p := fun row : Row => row.rowid != old.rowid) (l := rest)).countP_le (p := predicate)
      cases condition : predicate old <;> simp [condition] <;> omega
    · have smaller := induction later
      cases condition : predicate first <;> cases kept : first.rowid != old.rowid <;>
        simp [condition, kept] <;> omega

/-- For every present child and parent table, an existing parent scan with no extra rows
has the count of matching stored child rows, with the requested self-row exclusion.
Proof sketch: scan order is a permutation and does not change the filtered count. -/
theorem childRows_countP {database : Database} {link : ForeignKeyLink} {child : Table}
    (present : database.table link.child = some child) {position : Nat} {parent : CatalogTable}
    (parentAt : database.catalog.tableAt position = some parent) (key : ParentKey) (old : Row) (exclude : Bool) :
    (childRows database link key position old [] exclude).length =
      child.rows.countP (fun row => childMatches child.shape parent link key old row &&
        !(exclude && link.child == position && row.rowid == old.rowid)) := by
  simp only [childRows, present, parentAt, List.append_nil]
  rw [← List.countP_eq_length_filter]
  exact child.scanRows_perm.countP_eq _

/-! Per-link violation counts when a fresh row is appended. -/

/-- If every matched list element satisfies the original predicate, the remaining
predicate count plus the matched count equals the original count. Proof sketch: list induction. -/
private theorem countP_subtract_matches {α : Type} (rows : List α) (before matched : α → Bool)
    (unresolved : ∀ row ∈ rows, matched row = true → before row = true) :
    rows.countP (fun row => before row && !matched row) + rows.countP matched = rows.countP before := by
  induction rows with
  | nil => rfl
  | cons row rest induction =>
    have first := unresolved row (by simp)
    have later := induction (fun other member => unresolved other (by simp [member]))
    cases b : before row <;> cases m : matched row <;> simp_all <;> omega

/-- For every aligned parent table and link to it, under storedness, comparison
consistency and enlarged-table uniqueness, the after-append violation count plus the
old children matched by the new parent equals the old violation count plus the new
row violation when this is also the child table. Proof sketch: old matched children
were exactly repaired violations; count the appended self-child separately. -/
theorem ForeignKeyLink.violationCount_append_parent {database : Database} {position : Nat} {parent child : Table}
    (present : database.table position = some parent) (aligned : position < database.rows.length)
    (link : ForeignKeyLink) (key : ParentKey) (located : link.parent = .located position key)
    (childAt : database.table link.child = some child) (childStored : child.RowsStored)
    (new : Row) (newStored : new.Stored parent.shape.columns)
    (consistent : link.LookupScanConsistent child.shape parent.shape key) (keys : List UniqueKey)
    (unique : ({parent with rows := parent.rows ++ [new]} : Table).KeysUnique keys)
    (distinct : ({parent with rows := parent.rows ++ [new]} : Table).RowidsDistinct)
    (selectedUnique : ∀ pairs, key = .columns pairs → UniqueKey.ofColumns parent.shape.columns (pairs.map Prod.snd) ∈ keys) :
    ((database.setRows position (parent.rows ++ [new])).rowsAt link.child).countP
        (fun row => !link.satisfied (database.setRows position (parent.rows ++ [new])) row) +
      (childRows database link key position new [] false).length =
      (database.rowsAt link.child).countP (fun row => !link.satisfied database row) +
      (if !link.satisfied (database.setRows position (parent.rows ++ [new])) new && link.child == position then 1 else 0) := by
  let after := database.setRows position (parent.rows ++ [new])
  have counted := countP_subtract_matches child.rows
    (fun row => !link.satisfied database row) (fun row => childMatches child.shape parent.shape link key new row)
    (fun row inside matched => by
      have unresolved := ForeignKeyLink.matching_new_parent_unsatisfied present link key located child.shape new row
        newStored ((Table.RowsStored_iff_forall _).mp childStored row inside) consistent
        keys unique distinct selectedUnique matched
      simpa using unresolved)
  have comparisons : child.rows.countP (fun row => !link.satisfied after row) =
      child.rows.countP (fun row => !link.satisfied database row && !childMatches child.shape parent.shape link key new row) := by
    apply List.countP_congr
    intro row inside
    rw [ForeignKeyLink.unsatisfied_append_parent present aligned link key located child.shape new row newStored
      ((Table.RowsStored_iff_forall _).mp childStored row inside) consistent]
  rw [← comparisons] at counted
  have atShape : database.catalog.tableAt position = some parent.shape := by
    obtain ⟨shape, atShape, same⟩ := Option.map_eq_some_iff.mp ((Database.table_eq _ _).symm.trans present)
    subst parent
    exact atShape
  rw [childRows_countP childAt atShape]
  simp only [Bool.false_and, Bool.not_false, Bool.and_true]
  by_cases self : link.child = position
  · have equal : child = parent := Option.some.inj (childAt.symm.trans (self ▸ present))
    subst child
    simp only [self, beq_self_eq_true, Bool.and_true, Database.rowsAt_eq, present,
      Database.table_setRows _ present aligned, Option.map_some, Option.getD_some,
      List.countP_append, List.countP_singleton]
    dsimp only [after] at counted
    omega
  · have other : after.rowsAt link.child = database.rowsAt link.child := by
      simp only [after, Database.rowsAt_eq, database.table_setRows_other _ self]
    change (after.rowsAt link.child).countP _ + _ = _
    rw [other]
    have childDifferent : (link.child == position) = false := by simp [self]
    simpa only [Database.rowsAt_eq, childAt, Option.map_some, Option.getD_some, childDifferent,
      Bool.and_false, Bool.false_eq_true, ite_false, Nat.add_zero, after] using counted

/-- For every aligned table and link whose located parent is elsewhere, append adds
exactly the new row violation when the changed table is the child table, and otherwise
leaves the violation count unchanged. Missing and mismatched parents also satisfy this law.
Proof sketch: the parent lookup is unchanged; only a child-table append adds a row. -/
theorem ForeignKeyLink.violationCount_append_other {database : Database} {position : Nat} {table : Table}
    (present : database.table position = some table) (aligned : position < database.rows.length)
    (new : Row) (link : ForeignKeyLink)
    (untouched : ∀ parent key, link.parent = .located parent key → parent ≠ position) :
    ((database.setRows position (table.rows ++ [new])).rowsAt link.child).countP
        (fun row => !link.satisfied (database.setRows position (table.rows ++ [new])) row) =
      (database.rowsAt link.child).countP (fun row => !link.satisfied database row) +
      (if !link.satisfied (database.setRows position (table.rows ++ [new])) new && link.child == position then 1 else 0) := by
  have comparisons : (fun row => !link.satisfied (database.setRows position (table.rows ++ [new])) row) =
      (fun row => !link.satisfied database row) := by
    funext row
    rw [ForeignKeyLink.satisfied_setRows_other link database position _ row untouched]
  rw [comparisons]
  by_cases child : link.child = position
  · simp only [child, beq_self_eq_true, Bool.and_true, Database.rowsAt_eq,
      Database.table_setRows _ present aligned, present, Option.map_some, Option.getD_some,
      List.countP_append, List.countP_singleton]
    rw [ForeignKeyLink.satisfied_setRows_other link database position _ new untouched]
  · have other : (database.setRows position (table.rows ++ [new])).rowsAt link.child = database.rowsAt link.child := by
      simp only [Database.rowsAt_eq, database.table_setRows_other _ child]
    simp [other, child]

/-! The database-wide violation equation for physical row insertion. -/

/-- The number of old child rows repaired by this parent insertion for a link
located at the changed position. Other parent positions and missing/mismatched mappings
contribute zero. The count uses the existing engine scan without a stale row. -/
def parentInsertionMatches (database : Database) (position : Nat) (new : Row) (link : ForeignKeyLink) : Nat :=
  match link.parent with
  | .located parent key => if parent = position then (childRows database link key position new [] false).length else 0
  | .missing | .mismatch _ => 0

/-- If each list element satisfies its count equation, summing those equations
gives the total equation with one added unit for each true predicate. Proof sketch: list induction. -/
private theorem sum_delta_eq {α : Type} (xs : List α) (left right added : α → Nat) (predicate : α → Bool)
    (each : ∀ x ∈ xs, left x + added x = right x + (if predicate x then 1 else 0)) :
    (xs.map left).sum + (xs.map added).sum = (xs.map right).sum + xs.countP predicate := by
  induction xs with
  | nil => simp
  | cons x xs induction =>
    have first := each x (by simp)
    have rest := induction (fun x member => each x (by simp [member]))
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    cases test : predicate x <;> simp [test] at first ⊢ <;> omega

/-- For every aligned present table and stored new row, assume all stored rows,
uniqueness of the enlarged table, and lookup/scan consistency for every link targeting it.
Each selected column mapping must name an ordinary unique key of that table. Then the
after-append violation total plus repaired old-child counts equals the old total plus
violations of the appended row. Self-references are included. Proof sketch: apply the
per-link equations and sum over all declared links. -/
theorem Database.foreignKeyViolations_append_parent {database : Database} {position : Nat} {parent : Table}
    (present : database.table position = some parent) (aligned : position < database.rows.length)
    (stored : database.RowsStored) (new : Row) (newStored : new.Stored parent.shape.columns)
    (unique : ({parent with rows := parent.rows ++ [new]} : Table).KeysUnique (database.catalog.uniqueKeys position parent.shape))
    (distinct : ({parent with rows := parent.rows ++ [new]} : Table).RowidsDistinct)
    (consistent : ∀ link ∈ database.catalog.foreignKeyLinks, ∀ key child,
      link.parent = .located position key → database.table link.child = some child →
      link.LookupScanConsistent child.shape parent.shape key)
    (selectedUnique : ∀ link ∈ database.catalog.foreignKeyLinks, ∀ pairs,
      link.parent = .located position (.columns pairs) →
      UniqueKey.ofColumns parent.shape.columns (pairs.map Prod.snd) ∈ database.catalog.uniqueKeys position parent.shape) :
    (database.setRows position (parent.rows ++ [new])).foreignKeyViolations +
      (database.catalog.foreignKeyLinks.map (parentInsertionMatches database position new)).sum =
      database.foreignKeyViolations +
      (childLinks database.catalog.foreignKeyLinks position).countP
        (fun link => !link.satisfied (database.setRows position (parent.rows ++ [new])) new) := by
  have storedAt := (Database.EveryTable_iff _ _).mp ((Database.RowsStored_iff _).mp stored)
  let after := database.setRows position (parent.rows ++ [new])
  have each : ∀ link ∈ database.catalog.foreignKeyLinks,
      (after.rowsAt link.child).countP (fun row => !link.satisfied after row) +
        parentInsertionMatches database position new link =
      (database.rowsAt link.child).countP (fun row => !link.satisfied database row) +
        (if !link.satisfied after new && link.child == position then 1 else 0) := by
    intro link inside
    by_cases located : ∃ key, link.parent = .located position key
    · obtain ⟨key, selected⟩ := located
      have childMember : link ∈ childLinks database.catalog.foreignKeyLinks link.child := by
        simp only [childLinks_eq, List.mem_reverse, List.mem_filter, beq_self_eq_true, and_true]
        exact inside
      obtain ⟨_, _, shape, atShape, _⟩ := (database.catalog.mem_childLinks_iff _ _).mp childMember
      let child : Table := {shape, rows := database.rows.getD link.child []}
      have childAt : database.table link.child = some child := by simp only [Database.table_eq, atShape, Option.map_some, child]
      have count := ForeignKeyLink.violationCount_append_parent present aligned link key selected childAt
        (storedAt link.child child childAt) new newStored (consistent link inside key child selected childAt)
        (database.catalog.uniqueKeys position parent.shape) unique distinct
        (fun pairs same => selectedUnique link inside pairs (same ▸ selected))
      simpa only [parentInsertionMatches, selected, ite_true, after] using count
    · have untouched : ∀ other key, link.parent = .located other key → other ≠ position := by
        intro other key selected equal
        subst other
        exact located ⟨key, selected⟩
      have count := ForeignKeyLink.violationCount_append_other present aligned new link untouched
      have zero : parentInsertionMatches database position new link = 0 := by
        unfold parentInsertionMatches
        cases selected : link.parent with
        | missing => rfl
        | mismatch other => rfl
        | located other key => simp [untouched other key selected]
      simpa only [zero, Nat.add_zero, after] using count
  have count := sum_delta_eq database.catalog.foreignKeyLinks
    (fun link => (after.rowsAt link.child).countP (fun row => !link.satisfied after row))
    (fun link => (database.rowsAt link.child).countP (fun row => !link.satisfied database row))
    (parentInsertionMatches database position new)
    (fun link => !link.satisfied after new && link.child == position) each
  simpa only [Database.foreignKeyViolations_eq, childLinks_eq, List.countP_reverse,
    List.countP_filter, after, Database.setRows_eq] using count

/-! Per-link violation bounds for deleting a parent or an unrelated row. -/

/-- A predicate count is bounded by two other counts when every counted member satisfies
at least one of their predicates.
Proof sketch: induct on the list and compare the three tests at the head. -/
private theorem countP_le_two {α : Type} (rows : List α) (after before added : α → Bool)
    (covered : ∀ row ∈ rows, after row = true → before row = true ∨ added row = true) :
    rows.countP after ≤ rows.countP before + rows.countP added := by
  induction rows with
  | nil => simp
  | cons row rest induction =>
    have first := covered row (by simp)
    have later := induction (fun other member => covered other (by simp [member]))
    cases hAfter : after row <;> cases hBefore : before row <;> cases hAdded : added row <;>
      simp_all <;> omega

/-- For every located link, deleting a present parent row produces at most the original
violation count plus its child-scan count, less the old row's violation when it is also a child.
Rows are aligned, parent rowids are distinct, both tables store their values, and lookup/scan
comparisons agree for all stored pairs. This includes self-references. Proof sketch: every
new violation has a removed-parent scan witness; deleting the self-row removes its old
violation and excludes it from the scan. -/
theorem ForeignKeyLink.violationCount_remove_parent {database : Database} {position : Nat} {parent child : Table}
    (present : database.table position = some parent) (aligned : position < database.rows.length)
    (distinct : parent.RowidsDistinct) (stored : parent.RowsStored)
    (old : Row) (member : old ∈ parent.rows) (link : ForeignKeyLink) (key : ParentKey)
    (located : link.parent = .located position key) (childAt : database.table link.child = some child)
    (childStored : child.RowsStored) (consistent : link.LookupScanConsistent child.shape parent.shape key) :
    ((database.setRows position (parent.rows.filter (·.rowid != old.rowid))).rowsAt link.child).countP
        (fun row => !link.satisfied (database.setRows position (parent.rows.filter (·.rowid != old.rowid))) row) +
      (if !link.satisfied database old && link.child == position then 1 else 0) ≤
      (database.rowsAt link.child).countP (fun row => !link.satisfied database row) +
      (childRows database link key position old [] true).length := by
  let after := database.setRows position (parent.rows.filter (·.rowid != old.rowid))
  have atShape := Database.tableAt_of_table present
  rw [childRows_countP childAt atShape]
  have covered (row : Row) (inside : row ∈ child.rows) (failed : (!link.satisfied after row) = true) :
      (!link.satisfied database row) = true ∨ childMatches child.shape parent.shape link key old row = true := by
    have out := ForeignKeyLink.unsatisfied_remove_parent present aligned distinct stored old member link key
      located child.shape row ((Table.RowsStored_iff_forall _).mp childStored row inside) consistent (by simpa using failed)
    simpa using out
  by_cases self : link.child = position
  · have equal : child = parent := Option.some.inj (childAt.symm.trans (self ▸ present))
    subst child
    have bounds := countP_le_two (parent.rows.filter (·.rowid != old.rowid))
      (fun row => !link.satisfied after row) (fun row => !link.satisfied database row)
      (fun row => childMatches parent.shape parent.shape link key old row)
      (fun row inside => covered row (List.mem_filter.mp inside).1)
    have removed := countP_remove_rowid (fun row => !link.satisfied database row) parent.rows old member
    have scan : (parent.rows.filter (·.rowid != old.rowid)).countP
        (fun row => childMatches parent.shape parent.shape link key old row) =
        parent.rows.countP (fun row => childMatches parent.shape parent.shape link key old row &&
          !(true && link.child == position && row.rowid == old.rowid)) := by
      simp only [List.countP_filter, self, beq_self_eq_true, Bool.true_and]
      rfl
    rw [scan] at bounds
    dsimp only [after] at bounds
    simp only [self, beq_self_eq_true, Bool.true_and] at bounds
    simp only [self, beq_self_eq_true, Bool.and_true, Database.rowsAt_eq, present,
      Database.table_setRows _ present aligned, Option.map_some, Option.getD_some, Bool.true_and]
    omega
  · have other : after.rowsAt link.child = database.rowsAt link.child := by
      simp only [after, Database.rowsAt_eq, database.table_setRows_other _ self]
    change (after.rowsAt link.child).countP _ + _ ≤ _
    rw [other]
    have bounds := countP_le_two child.rows (fun row => !link.satisfied after row)
      (fun row => !link.satisfied database row) (fun row => childMatches child.shape parent.shape link key old row) covered
    have childDifferent : (link.child == position) = false := by simp [self]
    simpa only [Database.rowsAt_eq, childAt, Option.map_some, Option.getD_some, childDifferent,
      Bool.and_false, Bool.false_and, Bool.not_false, Bool.and_true, Bool.false_eq_true,
      ite_false, Nat.add_zero, after] using bounds

/-- For every link whose located parent is not the deletion target, deleting a present row
creates no new violations and removes that row's violation when it is a child of the link.
Rows are aligned; duplicate rowids are allowed. Proof sketch: parent comparisons are unchanged,
and filtering child rows removes at least the old row's contribution. -/
theorem ForeignKeyLink.violationCount_remove_other {database : Database} {position : Nat} {table : Table}
    (present : database.table position = some table) (aligned : position < database.rows.length)
    (old : Row) (member : old ∈ table.rows) (link : ForeignKeyLink)
    (untouched : ∀ parent key, link.parent = .located parent key → parent ≠ position) :
    ((database.setRows position (table.rows.filter (·.rowid != old.rowid))).rowsAt link.child).countP
        (fun row => !link.satisfied (database.setRows position (table.rows.filter (·.rowid != old.rowid))) row) +
      (if !link.satisfied database old && link.child == position then 1 else 0) ≤
      (database.rowsAt link.child).countP (fun row => !link.satisfied database row) := by
  have comparisons : (fun row => !link.satisfied (database.setRows position (table.rows.filter (·.rowid != old.rowid))) row) =
      (fun row => !link.satisfied database row) := by
    funext row
    rw [ForeignKeyLink.satisfied_setRows_other link database position _ row untouched]
  rw [comparisons]
  by_cases child : link.child = position
  · simp only [child, beq_self_eq_true, Bool.and_true, Database.rowsAt_eq,
      Database.table_setRows _ present aligned, present, Option.map_some, Option.getD_some]
    exact countP_remove_rowid _ table.rows old member
  · have other : (database.setRows position (table.rows.filter (·.rowid != old.rowid))).rowsAt link.child =
        database.rowsAt link.child := by
      simp only [Database.rowsAt_eq, database.table_setRows_other _ child]
    simp [other, child]

end Belay.Sqlite.Model
