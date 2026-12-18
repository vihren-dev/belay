module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.CountWriteLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.DeleteCounterLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.ParentRowLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Mutation.Writes.UpsertExecution
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
import Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.CountWriteLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.DeleteCounterLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import all Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

public section

set_option doc.verso true

/-! Foreign-key observations and unique-key facts under row permutation. -/

namespace Belay.Sqlite.Model

/-- For every parent lookup without a self shortcut, permuting the parent rows keeps
the result. Proof sketch: lookup is the same existential test over the permuted list. -/
theorem parentFound_perm (parent : CatalogTable) (key : ParentKey) (link : ForeignKeyLink)
    (values : List Value) {rows other : List Row} (permuted : rows.Perm other) :
    parentFound parent key link values rows none = parentFound parent key link values other none := by
  rw [parentFound_any parent key link values rows, parentFound_any parent key link values other]
  exact permuted.any_eq

/-- For every two databases with equal catalogs and pairwise permuted table rows, each
link has equal satisfaction on every supplied child row. Proof sketch: parent lookup ignores
row order, while the NULL test and selected mapping are unchanged. -/
theorem ForeignKeyLink.satisfied_rows_perm {before after : Database}
    (catalog : after.catalog = before.catalog) (rows : ∀ position, (before.rowsAt position).Perm (after.rowsAt position))
    (link : ForeignKeyLink) (row : Row) : link.satisfied before row = link.satisfied after row := by
  simp only [ForeignKeyLink.satisfied_eq, catalog]
  cases selected : link.parent with
  | missing | mismatch other => rfl
  | located other key =>
    cases atShape : before.catalog.tableAt other with
    | none => simp [atShape]
    | some shape => simp only [atShape, parentFound_perm shape key link row.values (rows other)]

/-- For every two databases with equal catalogs and pairwise permuted table rows, their
total FK violation counts are equal. Proof sketch: satisfaction is unchanged and permutation
preserves each child-row count. -/
theorem Database.foreignKeyViolations_rows_perm {before after : Database}
    (catalog : after.catalog = before.catalog) (rows : ∀ position, (before.rowsAt position).Perm (after.rowsAt position)) :
    before.foreignKeyViolations = after.foreignKeyViolations := by
  simp only [Database.foreignKeyViolations_eq]
  rw [catalog]
  congr 1
  apply List.map_congr_left
  intro link _
  have equal : (fun row => !link.satisfied before row) = (fun row => !link.satisfied after row) := by
    funext row
    rw [ForeignKeyLink.satisfied_rows_perm catalog rows]
  rw [equal]
  exact (rows link.child).countP_eq _

/-- For every unique-key list and two tables with permuted rows, uniqueness of the first
implies uniqueness of the second. Shapes need not agree: this fact uses the supplied keys.
Proof sketch: pairwise unequal-key checks are symmetric and invariant under permutation. -/
theorem Table.KeysUnique.perm {keys : List UniqueKey} {table other : Table}
    (unique : table.KeysUnique keys) (permuted : table.rows.Perm other.rows) : other.KeysUnique keys := by
  intro key member
  apply (unique key member).perm permuted
  intro first second different
  apply Bool.eq_false_iff.mpr
  intro equal
  have reverse := LiteralData.keyEqual_symm equal
  rw [different] at reverse
  contradiction

/-- For every list with distinct rowids, a member old row and any new row, replacing
the old rowid in place gives a permutation of removing it and appending the new row.
Proof sketch: distinctness leaves exactly one replacement position; move that row to the end. -/
theorem replaceRow_perm_append (rows : List Row) (old new : Row) (distinct : (rows.map Row.rowid).Nodup)
    (member : old ∈ rows) :
    (rows.map fun row => if row.rowid == old.rowid then new else row).Perm
      ((rows.filter (·.rowid != old.rowid)) ++ [new]) := by
  induction rows with
  | nil => contradiction
  | cons first rest induction =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    by_cases same : first.rowid = old.rowid
    · have separated : ∀ row ∈ rest, row.rowid ≠ old.rowid := by
        intro row member equal
        exact distinct.1 (List.mem_map.mpr ⟨row, member, equal.trans same.symm⟩)
      have filtered : rest.filter (·.rowid != old.rowid) = rest :=
        List.filter_eq_self.mpr (fun row member => by simpa using separated row member)
      have mapped : (rest.map fun row => if row.rowid == old.rowid then new else row) = rest := by
        calc
          _ = rest.map id := by
            apply List.map_congr_left
            intro row member
            simp [separated row member]
          _ = rest := List.map_id rest
      simp only [List.map_cons, same, beq_self_eq_true, ite_true, List.filter_cons,
        bne_self_eq_false, Bool.false_eq_true, ite_false, filtered, mapped]
      simpa only [List.singleton_append] using (List.perm_append_comm (l₁ := [new]) (l₂ := rest))
    · have oldIn : old ∈ rest := by
        rcases List.mem_cons.mp member with equal | later
        · subst first; contradiction
        · exact later
      have remaining := induction distinct.2 oldIn
      simpa [same] using remaining.cons first

/-- For every aligned present table, replacing its rows with either of two permuted
lists gives permuted rows at every database position. Proof sketch: the target has the supplied
permutation, and every other table is unchanged. -/
theorem Database.rowsAt_setRows_perm {database : Database} {position : Nat} {table : Table}
    (present : database.table position = some table) (aligned : position < database.rows.length)
    {rows other : List Row} (permuted : rows.Perm other) (target : Nat) :
    ((database.setRows position rows).rowsAt target).Perm ((database.setRows position other).rowsAt target) := by
  by_cases same : target = position
  · subst target
    simpa only [Database.rowsAt_eq, Database.table_setRows _ present aligned, Option.map_some, Option.getD_some] using permuted
  · simp only [Database.rowsAt_eq, Database.table_setRows_other _ _ same]
    exact List.Perm.refl _

/-! The global replacement count follows from physical removal and append. -/

/-- For every aligned present table with distinct rowids and stored database rows,
replacing a member by a stored row gives the displayed violation-count bound. The replacement
must have distinct rowids and selected unique keys; scans and lookups must agree for every
stored row pair at the input table shapes, and each selected column mapping must name a unique
key. The bound adds old-child failures and new-parent repairs on the left, and old-parent
matches and new-child failures on the right. Proof sketch: compose physical removal and append
count laws, then transport through the in-place replacement permutation. -/
theorem Database.foreignKeyViolations_replace_parent {database : Database} {position : Nat} {table : Table}
    (present : database.table position = some table) (aligned : position < database.rows.length)
    (distinct : table.RowidsDistinct) (stored : database.RowsStored)
    (old new : Row) (member : old ∈ table.rows) (newStored : new.Stored table.shape.columns)
    (unique : (LiteralData.replaceRow table old new).KeysUnique (database.catalog.uniqueKeys position table.shape))
    (nextDistinct : (LiteralData.replaceRow table old new).RowidsDistinct)
    (consistent : ∀ link ∈ database.catalog.foreignKeyLinks, ∀ key child,
      link.parent = .located position key → database.table link.child = some child →
      link.LookupScanConsistent child.shape table.shape key)
    (selectedUnique : ∀ link ∈ database.catalog.foreignKeyLinks, ∀ pairs,
      link.parent = .located position (.columns pairs) →
      UniqueKey.ofColumns table.shape.columns (pairs.map Prod.snd) ∈ database.catalog.uniqueKeys position table.shape) :
    let removed := database.setRows position (table.rows.filter (·.rowid != old.rowid))
    let after := database.setRows position (LiteralData.replaceRow table old new).rows
    after.foreignKeyViolations +
      (childLinks database.catalog.foreignKeyLinks position).countP (fun link => !link.satisfied database old) +
      (database.catalog.foreignKeyLinks.map (parentInsertionMatches removed position new)).sum ≤
      database.foreignKeyViolations +
      (database.catalog.foreignKeyLinks.map (parentRemovalMatches database position old)).sum +
      (childLinks database.catalog.foreignKeyLinks position).countP (fun link => !link.satisfied after new) := by
  let remaining := table.rows.filter (·.rowid != old.rowid)
  let removed := database.setRows position remaining
  let next := database.setRows position (remaining ++ [new])
  have atRemoved : removed.table position = some { table with rows := remaining } :=
    Database.table_setRows remaining present aligned
  have alignedRemoved : position < removed.rows.length := by simpa [removed, Database.setRows_eq] using aligned
  have tableRows := Database.table_rows_eq present
  have storedRemoved : removed.RowsStored := by
    have preserved := rowsStoredLaws.sublist database position (fun rows => rows.filter (·.rowid != old.rowid))
      stored (fun _ => List.filter_sublist)
    simpa only [removed, remaining, tableRows] using preserved
  have comparisonRemoved : ∀ link ∈ database.catalog.foreignKeyLinks, ∀ key child,
      link.parent = .located position key → removed.table link.child = some child →
      link.LookupScanConsistent child.shape table.shape key := by
    intro link inside key child selected atChild
    by_cases self : link.child = position
    · rw [self, atRemoved, Option.some.injEq] at atChild
      subst child
      exact consistent link inside key table selected (self ▸ present)
    · rw [Database.table_setRows_other database remaining self] at atChild
      exact consistent link inside key child selected atChild
  have permuted : (LiteralData.replaceRow table old new).rows.Perm (remaining ++ [new]) :=
    replaceRow_perm_append table.rows old new ((Table.rowidsDistinct_iff_nodup _).mp distinct) member
  have uniqueNext : ({ table with rows := remaining ++ [new] } : Table).KeysUnique
      (database.catalog.uniqueKeys position table.shape) := unique.perm permuted
  have distinctNext : ({ table with rows := remaining ++ [new] } : Table).RowidsDistinct :=
    (Table.rowidsDistinct_iff_nodup _).mpr
      ((permuted.map Row.rowid).nodup_iff.mp ((Table.rowidsDistinct_iff_nodup _).mp nextDistinct))
  have removedCount := Database.foreignKeyViolations_remove_parent present aligned distinct stored old member consistent
  have sameCatalog : removed.catalog = database.catalog := by simp only [removed, Database.setRows_eq]
  have appendedCount := Database.foreignKeyViolations_append_parent atRemoved alignedRemoved storedRemoved new newStored
    (by rw [sameCatalog]; exact uniqueNext) distinctNext
    (by rw [sameCatalog]; exact comparisonRemoved) (by rw [sameCatalog]; exact selectedUnique)
  have afterAppend : removed.setRows position (remaining ++ [new]) = next := by
    simp only [removed, next, Database.setRows_eq, List.set_set]
  rw [afterAppend, sameCatalog] at appendedCount
  have rowPerm := database.rowsAt_setRows_perm present aligned permuted
  have countPerm := Database.foreignKeyViolations_rows_perm
    (before := database.setRows position (LiteralData.replaceRow table old new).rows) (after := next) (by simp only [next, Database.setRows_eq]) rowPerm
  have childPerm : (childLinks database.catalog.foreignKeyLinks position).countP
      (fun link => !link.satisfied (database.setRows position (LiteralData.replaceRow table old new).rows) new) =
      (childLinks database.catalog.foreignKeyLinks position).countP (fun link => !link.satisfied next new) := by
    apply List.countP_congr
    intro link _
    rw [ForeignKeyLink.satisfied_rows_perm
      (before := database.setRows position (LiteralData.replaceRow table old new).rows) (after := next) (by simp only [next, Database.setRows_eq]) rowPerm]
  dsimp only
  rw [childPerm, countPerm]
  change next.foreignKeyViolations +
    (childLinks database.catalog.foreignKeyLinks position).countP (fun link => !link.satisfied database old) +
    (database.catalog.foreignKeyLinks.map (parentInsertionMatches removed position new)).sum ≤ _
  change removed.foreignKeyViolations + _ ≤ _ at removedCount
  change next.foreignKeyViolations +
    (database.catalog.foreignKeyLinks.map (parentInsertionMatches removed position new)).sum =
    removed.foreignKeyViolations +
    (childLinks database.catalog.foreignKeyLinks position).countP (fun link => !link.satisfied next new) at appendedCount
  omega

/-! Unchanged contributions cancel when UPDATE processes only selected foreign keys. -/

/-- For every Boolean pair equal outside a selected sublist, their full and selected
counts satisfy the displayed cancellation equality. -/
private theorem countP_cancel_filter {α : Type} (items : List α) (selected old new : α → Bool)
    (same : ∀ item ∈ items, selected item = false → old item = new item) :
    items.countP old + (items.filter selected).countP new =
      items.countP new + (items.filter selected).countP old := by
  induction items with
  | nil => rfl
  | cons first rest induction =>
    have remaining := induction (fun item member => same item (by simp [member]))
    cases chosen : selected first with
    | false =>
      have equal := same first (by simp) chosen
      simp [List.countP_cons, chosen, equal]
      omega
    | true => simp [List.countP_cons, chosen]; omega

/-- For every natural-valued pair equal outside a selected sublist, their full and
selected sums satisfy the displayed cancellation equality. -/
private theorem sum_cancel_filter {α : Type} (items : List α) (selected : α → Bool) (old new : α → Nat)
    (same : ∀ item ∈ items, selected item = false → old item = new item) :
    (items.map old).sum + ((items.filter selected).map new).sum =
      (items.map new).sum + ((items.filter selected).map old).sum := by
  induction items with
  | nil => rfl
  | cons first rest induction =>
    have remaining := induction (fun item member => same item (by simp [member]))
    cases chosen : selected first with
    | false =>
      have equal := same first (by simp) chosen
      simp [chosen, equal]
      omega
    | true => simp [chosen]; omega

/-- For every aligned parent and present child table, two parent rows agreeing on their
key have equal old/new scan lengths when the old row is physically removed. The old scan
excludes its self row; the new scan reads no stale row. Proof sketch: other-table rows stay,
while a self scan's exclusion equals the removal filter. -/
theorem childRows_unchanged_parent {database : Database} {position : Nat} {parent child : Table}
    (present : database.table position = some parent) (aligned : position < database.rows.length)
    (link : ForeignKeyLink) (key : ParentKey) (childAt : database.table link.child = some child)
    (old new : Row) (sameKey : key.RowAgrees old new) :
    (childRows database link key position old [] true).length =
      (childRows (database.setRows position (parent.rows.filter (·.rowid != old.rowid)))
        link key position new [] false).length := by
  have parentAt : database.catalog.tableAt position = some parent.shape := by
    obtain ⟨shape, parentAt, equal⟩ := Option.map_eq_some_iff.mp ((Database.table_eq _ _).symm.trans present)
    subst parent
    exact parentAt
  let removed := database.setRows position (parent.rows.filter (·.rowid != old.rowid))
  have stillPresent : removed.catalog.tableAt position = some parent.shape := by
    simpa only [removed, Database.setRows_catalog] using parentAt
  by_cases self : link.child = position
  · have childSame : child = parent := by rw [self, present] at childAt; exact Option.some.inj childAt.symm
    subst child
    have nextChild : removed.table link.child = some { parent with rows := parent.rows.filter (·.rowid != old.rowid) } := by
      rw [self]
      exact Database.table_setRows _ present aligned
    rw [childRows_countP childAt parentAt, childRows_countP nextChild stillPresent]
    simp only [self, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.not_false, Bool.and_true,
      List.countP_filter, childMatches_congr_parent_key sameKey]
    rfl
  · have nextChild : removed.table link.child = some child := by
      rw [Database.table_setRows_other database _ self]
      exact childAt
    rw [childRows_countP childAt parentAt, childRows_countP nextChild stillPresent]
    have different : (link.child == position) = false := beq_eq_false_iff_ne.mpr self
    simp only [different, childMatches_congr_parent_key sameKey, Bool.true_and, Bool.false_and,
      Bool.not_false, Bool.and_true]

/-- For every catalog link and aligned present target table, removing an old row and
using a new row with the same selected parent key gives equal old/new scan contributions.
Links to other positions, or without a located parent, need no key equality and contribute zero.
Proof sketch: the selected child table exists, and its unchanged-key scan lengths agree. -/
theorem parentMatches_unchanged {database : Database} {position : Nat} {parent : Table}
    (present : database.table position = some parent) (aligned : position < database.rows.length)
    (old new : Row) (link : ForeignKeyLink) (member : link ∈ database.catalog.foreignKeyLinks)
    (agrees : ∀ key, link.parent = .located position key → key.RowAgrees old new) :
    parentRemovalMatches database position old link =
      parentInsertionMatches (database.setRows position (parent.rows.filter (·.rowid != old.rowid))) position new link := by
  cases selected : link.parent with
  | missing | mismatch other => simp [parentRemovalMatches, parentInsertionMatches, selected]
  | located other key =>
    by_cases equal : other = position
    · subst other
      have childMember : link ∈ childLinks database.catalog.foreignKeyLinks link.child := by
        simp only [childLinks_eq, List.mem_reverse, List.mem_filter, beq_self_eq_true, and_true]
        exact member
      obtain ⟨_, _, shape, atShape, _⟩ := (database.catalog.mem_childLinks_iff _ _).mp childMember
      let child : Table := {shape, rows := database.rows.getD link.child []}
      have atChild : database.table link.child = some child := by simp only [Database.table_eq, atShape, Option.map_some, child]
      simp only [parentRemovalMatches, parentInsertionMatches, selected, ite_true]
      exact childRows_unchanged_parent present aligned link key atChild old new (agrees key selected)
    · simp [parentRemovalMatches, parentInsertionMatches, selected, equal]

/-- Under the full replacement-count law's storage, rowid, uniqueness and comparison
premises, the same bound holds with selected child and parent checks only. Every omitted child
must keep its projection and any self-parent key; every omitted parent must keep its selected
key. Proof sketch: unchanged checks have equal old/new contributions, which cancel from the
full equation. The selections may be empty and may preserve duplicate links. -/
theorem Database.foreignKeyViolations_replace_selected {database : Database} {position : Nat} {table : Table}
    (present : database.table position = some table) (aligned : position < database.rows.length)
    (distinct : table.RowidsDistinct) (stored : database.RowsStored)
    (old new : Row) (member : old ∈ table.rows) (newStored : new.Stored table.shape.columns)
    (unique : (LiteralData.replaceRow table old new).KeysUnique (database.catalog.uniqueKeys position table.shape))
    (nextDistinct : (LiteralData.replaceRow table old new).RowidsDistinct)
    (consistent : ∀ link ∈ database.catalog.foreignKeyLinks, ∀ key child,
      link.parent = .located position key → database.table link.child = some child →
      link.LookupScanConsistent child.shape table.shape key)
    (selectedUnique : ∀ link ∈ database.catalog.foreignKeyLinks, ∀ pairs,
      link.parent = .located position (.columns pairs) →
      UniqueKey.ofColumns table.shape.columns (pairs.map Prod.snd) ∈ database.catalog.uniqueKeys position table.shape)
    (chooseChild chooseParent : ForeignKeyLink → Bool)
    (unchangedChild : ∀ link ∈ childLinks database.catalog.foreignKeyLinks position,
      chooseChild link = false → link.ChildAgrees old new ∧
        ∀ key, link.parent = .located position key → key.RowAgrees old new)
    (unchangedParent : ∀ link ∈ database.catalog.foreignKeyLinks, chooseParent link = false →
      ∀ key, link.parent = .located position key → key.RowAgrees old new) :
    let removed := database.setRows position (table.rows.filter (·.rowid != old.rowid))
    let after := database.setRows position (LiteralData.replaceRow table old new).rows
    after.foreignKeyViolations +
      ((childLinks database.catalog.foreignKeyLinks position).filter chooseChild).countP (fun link => !link.satisfied database old) +
      ((database.catalog.foreignKeyLinks.filter chooseParent).map (parentInsertionMatches removed position new)).sum ≤
      database.foreignKeyViolations +
      ((database.catalog.foreignKeyLinks.filter chooseParent).map (parentRemovalMatches database position old)).sum +
      ((childLinks database.catalog.foreignKeyLinks position).filter chooseChild).countP (fun link => !link.satisfied after new) := by
  have all := Database.foreignKeyViolations_replace_parent present aligned distinct stored old new member newStored
    unique nextDistinct consistent selectedUnique
  have children := countP_cancel_filter (childLinks database.catalog.foreignKeyLinks position) chooseChild
    (fun link => !link.satisfied database old)
    (fun link => !link.satisfied (database.setRows position (LiteralData.replaceRow table old new).rows) new) (by
      intro link inside inactive
      have unchanged := unchangedChild link inside inactive
      rw [unchanged.1.satisfied database,
        ForeignKeyLink.satisfied_replace_parent_frame present aligned distinct old new member link new unchanged.2])
  have parents := sum_cancel_filter database.catalog.foreignKeyLinks chooseParent
    (parentRemovalMatches database position old)
    (parentInsertionMatches (database.setRows position (table.rows.filter (·.rowid != old.rowid))) position new) (by
      intro link inside inactive
      exact parentMatches_unchanged present aligned old new link inside (unchangedParent link inside inactive))
  dsimp only at all ⊢
  omega

/-- For every link list, target and predicate, selecting parent links after filtering
equals filtering the selected parent links. Proof sketch: the filters commute through reversal. -/
theorem parentLinks_filter (links : List ForeignKeyLink) (position : Nat) (choose : ForeignKeyLink → Bool) :
    parentLinks (links.filter choose) position = (parentLinks links position).filter choose := by
  simp [parentLinks_eq, List.filter_filter, Bool.and_comm]

end Belay.Sqlite.Model
