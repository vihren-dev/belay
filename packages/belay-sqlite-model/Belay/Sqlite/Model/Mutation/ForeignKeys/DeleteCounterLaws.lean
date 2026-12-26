module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.CounterScansLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
public import Belay.Sqlite.Model.Mutation.ForeignKeys.LookupLaws
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.CountWriteLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
import Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.CounterScansLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws

public section

set_option doc.verso true

/-! The global counter bound across old-row checks and physical deletion, including self-references. -/

namespace Belay.Sqlite.Model

/-- Count the old row's matching children for a link whose located parent is the deletion
target, excluding its self-row. Other links contribute zero. This puts one parent-scan
contribution beside each catalog link for summation. -/
def parentRemovalMatches (database : Database) (position : Nat) (old : Row) (link : ForeignKeyLink) : Nat :=
  match link.parent with
  | .located parent key => if parent = position then (childRows database link key position old [] true).length else 0
  | .missing | .mismatch _ => 0

/-- Summing per-item bounds adds their predicate counts and nonnegative increments.
Proof sketch: induct on the list and split on the head predicate to add its contribution. -/
private theorem sum_delta_le {α : Type} (xs : List α) (left right added : α → Nat) (predicate : α → Bool)
    (each : ∀ x ∈ xs, left x + (if predicate x then 1 else 0) ≤ right x + added x) :
    (xs.map left).sum + xs.countP predicate ≤ (xs.map right).sum + (xs.map added).sum := by
  induction xs with
  | nil => simp
  | cons x xs induction =>
    have first := each x (by simp)
    have rest := induction (fun x member => each x (by simp [member]))
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    cases test : predicate x <;> simp [test] at first ⊢ <;> omega

/-- For every present old row, physical deletion increases the total violation count by
at most the matching parent-scan count, less its own unsatisfied child-link count. Rows are
aligned, the target has distinct rowids, every table stores its values, and every link to the
target has consistent lookup/scan comparisons. Proof sketch: sum the per-link deletion bounds;
catalog link membership supplies each child table, including self-references. -/
theorem Database.foreignKeyViolations_remove_parent {database : Database} {position : Nat} {parent : Table}
    (present : database.table position = some parent) (aligned : position < database.rows.length)
    (distinct : parent.RowidsDistinct) (stored : database.RowsStored)
    (old : Row) (member : old ∈ parent.rows)
    (consistent : ∀ link ∈ database.catalog.foreignKeyLinks, ∀ key child,
      link.parent = .located position key → database.table link.child = some child →
      link.LookupScanConsistent child.shape parent.shape key) :
    (database.setRows position (parent.rows.filter (·.rowid != old.rowid))).foreignKeyViolations +
      (childLinks database.catalog.foreignKeyLinks position).countP (fun link => !link.satisfied database old) ≤
      database.foreignKeyViolations +
      (database.catalog.foreignKeyLinks.map (parentRemovalMatches database position old)).sum := by
  have storedAt := (Database.EveryTable_iff _ _).mp ((Database.RowsStored_iff _).mp stored)
  let after := database.setRows position (parent.rows.filter (·.rowid != old.rowid))
  have each : ∀ link ∈ database.catalog.foreignKeyLinks,
      (after.rowsAt link.child).countP (fun row => !link.satisfied after row) +
        (if !link.satisfied database old && link.child == position then 1 else 0) ≤
      (database.rowsAt link.child).countP (fun row => !link.satisfied database row) +
        parentRemovalMatches database position old link := by
    intro link inside
    by_cases located : ∃ key, link.parent = .located position key
    · obtain ⟨key, selected⟩ := located
      have childMember : link ∈ childLinks database.catalog.foreignKeyLinks link.child := by
        simp only [childLinks_eq, List.mem_reverse, List.mem_filter, beq_self_eq_true, and_true]
        exact inside
      obtain ⟨_, _, shape, atShape, _⟩ := (database.catalog.mem_childLinks_iff _ _).mp childMember
      let child : Table := {shape, rows := database.rows.getD link.child []}
      have childAt : database.table link.child = some child := by simp only [Database.table_eq, atShape, Option.map_some, child]
      have bound := ForeignKeyLink.violationCount_remove_parent present aligned distinct (storedAt position parent present)
        old member link key selected childAt (storedAt link.child child childAt) (consistent link inside key child selected childAt)
      simpa only [parentRemovalMatches, selected, ite_true, after] using bound
    · have untouched : ∀ other key, link.parent = .located other key → other ≠ position := by
        intro other key selected equal
        subst other
        exact located ⟨key, selected⟩
      have bound := ForeignKeyLink.violationCount_remove_other present aligned old member link untouched
      have zero : parentRemovalMatches database position old link = 0 := by
        unfold parentRemovalMatches
        cases selected : link.parent with
        | missing => rfl
        | mismatch other => rfl
        | located other key => simp [untouched other key selected]
      simpa only [zero, Nat.add_zero, after] using bound
  have bound := sum_delta_le database.catalog.foreignKeyLinks
    (fun link => (after.rowsAt link.child).countP (fun row => !link.satisfied after row))
    (fun link => (database.rowsAt link.child).countP (fun row => !link.satisfied database row))
    (parentRemovalMatches database position old)
    (fun link => !link.satisfied database old && link.child == position) each
  simpa only [Database.foreignKeyViolations_eq, childLinks_eq, List.countP_reverse,
    List.countP_filter, after, Database.setRows_eq] using bound

/-- For every database and link list, the sum of deletion scan contributions equals the
old-row increment of its selected parent links. Missing links contribute zero; incompatible
links are retained by selection but also contribute zero. Proof sketch: filtering and
reversing the list preserve the sum of the nonzero located-target contributions. -/
theorem parentRemovalMatches_sum (database : Database) (position : Nat) (old : Row) (links : List ForeignKeyLink) :
    (links.map (parentRemovalMatches database position old)).sum =
      parentIncrements database position old (parentLinks links position) := by
  simp only [parentIncrements, parentLinks_eq, List.map_reverse, List.sum_reverse]
  induction links with
  | nil => rfl
  | cons link rest induction =>
    cases selected : link.parent with
    | missing => simpa [parentRemovalMatches, selected] using induction
    | mismatch other =>
      by_cases same : other = position <;> simpa [parentRemovalMatches, selected, same] using induction
    | located other key =>
      by_cases same : other = position <;> simp [parentRemovalMatches, selected, same, induction]

/-- For every state with the global counter bound, running its actual old-row checks and
then deleting a present row preserves that bound on success. A stop satisfies the stop-bound
predicate. Rows are aligned, the target has distinct rowids, all rows are stored, and every
link to the target has consistent lookup/scan comparisons. The ignore flag is unrestricted.
Proof sketch: old-row checks preserve rows and provide the required counter delta; the
physical deletion bound accounts for all child links and parent scans. An old-row stop is
undescribed and publishes no new rows. This phase law does not include later actions or triggers. -/
theorem oldSteps_remove_parent_counterBound {catalog : Catalog} {state : KeyState} {position : Nat} {table : Table}
    (bound : state.CounterBound catalog) (present : (state.database catalog).table position = some table)
    (aligned : position < state.rows.length) (distinct : table.RowidsDistinct)
    (stored : (state.database catalog).RowsStored) (old : Row) (member : old ∈ table.rows)
    (consistent : ∀ link ∈ catalog.foreignKeyLinks, ∀ key child,
      link.parent = .located position key → (state.database catalog).table link.child = some child →
      link.LookupScanConsistent child.shape table.shape key) (ignore : Bool) :
    ResultHolds (KeyState.CounterBound catalog) (KeyStop.CounterBound catalog)
      ((fun reached => reached.changeRows position (fun rows => rows.filter (·.rowid != old.rowid))) <$>
        oldSteps catalog state position old (childLinks catalog.foreignKeyLinks position)
          (parentLinks catalog.foreignKeyLinks position) ignore) := by
  have removed := Database.foreignKeyViolations_remove_parent present aligned distinct stored old member consistent
  rw [parentRemovalMatches_sum] at removed
  have lower := oldSteps_counter_delta catalog state position old
    (childLinks catalog.foreignKeyLinks position) (parentLinks catalog.foreignKeyLinks position) ignore
  have kept := oldSteps_rows catalog state position old
    (childLinks catalog.foreignKeyLinks position) (parentLinks catalog.foreignKeyLinks position) ignore
  have tableRows := KeyState.table_rows present
  cases result : oldSteps catalog state position old
      (childLinks catalog.foreignKeyLinks position) (parentLinks catalog.foreignKeyLinks position) ignore with
  | error stop =>
    rw [result] at kept
    dsimp only [ResultHolds] at kept
    subst stop
    trivial
  | ok reached =>
    rw [result] at kept lower
    dsimp only [ResultHolds] at kept lower
    change (reached.changeRows position (fun rows => rows.filter (·.rowid != old.rowid))).CounterBound catalog
    have same : (reached.changeRows position (fun rows => rows.filter (·.rowid != old.rowid))).database catalog =
        (state.database catalog).setRows position (table.rows.filter (·.rowid != old.rowid)) := by
      simp only [KeyState.changeRows, KeyState.database, Database.setRows_eq, kept, tableRows]
    unfold KeyState.CounterBound
    rw [same]
    change ((_ : Nat) : Int) ≤ reached.counter
    unfold KeyState.CounterBound at bound
    dsimp only [KeyState.database] at removed lower bound ⊢
    omega

/-- For any good input, actual row deletion preserves the foreign-key invariant on
success and its stop contract, provided applicable trigger programs and parent actions do
so and catalog-selected child scans agree with lookups. These callbacks describe the
nested runner, not the final deletion result. Missing targets keep the input invariant.
Proof sketch: bound the physical removal, then fold actual actions and trigger programs. -/
theorem deleteRow_counterBound {profile : Profile} {catalog : Catalog} {nested : NestedRun}
    (frame : RowFrame) (position : Nat) (record ignore fire : Bool)
    (programs : ∀ time cells state, KeyState.ForeignKeyInvariant profile catalog state →
      ResultHolds (fun pair : KeyState × Bool => KeyState.ForeignKeyInvariant profile catalog pair.1) (KeyStop.ForeignKeyInvariant profile catalog)
        (runPrograms catalog nested frame position time .delete cells state))
    (actions : ∀ link ∈ parentLinks catalog.foreignKeyLinks position, ∀ old state,
      KeyState.ForeignKeyInvariant profile catalog state → ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
        (runAction catalog (nested frame.action) link link.key.onDelete position old none state))
    (consistent : ∀ link ∈ catalog.foreignKeyLinks, ∀ key child parent,
      link.parent = .located position key → catalog.tableAt link.child = some child →
      catalog.tableAt position = some parent → link.LookupScanConsistent child parent key)
    {state : KeyState} (good : KeyState.ForeignKeyInvariant profile catalog state) (rowid : Int) :
    ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
      (deleteRow catalog catalog.foreignKeyLinks nested frame position record ignore fire state rowid) := by
  unfold deleteRow
  split
  · dsimp only
    split <;> refine ResultHolds.bind (good := fun pair : KeyState × Bool => KeyState.ForeignKeyInvariant profile catalog pair.1) ?_
      fun pair good => ?_
    all_goals first | exact programs _ _ _ good | exact good | skip
    all_goals
      obtain ⟨reached, ended⟩ := pair
      dsimp only
      split
      · exact good
      · split
        · rename_i old foundOld
          obtain ⟨table, found, member, rowidAt⟩ := KeyState.foundRow_table foundOld
          have bounded := oldSteps_remove_parent_counterBound good.2 found
            (KeyState.table_aligned good.admitted.rowsShaped found)
              ((Database.EveryTable_iff _ _).mp ((Database.RowidsDistinct_iff _).mp good.admitted.rowidsDistinct) position table found)
            good.admitted.rowsStored old member
            (fun link inside key child located childAt =>
              consistent link inside key child.shape table.shape located
                (KeyState.table_shape childAt) (KeyState.table_shape found)) ignore
          have same := oldSteps_store catalog reached position old
            (childLinks catalog.foreignKeyLinks position) (parentLinks catalog.foreignKeyLinks position) ignore
          have phase : ResultHolds (fun checked : KeyState =>
              KeyState.ForeignKeyInvariant profile catalog { checked.changeRows position (fun rows => rows.filter (·.rowid != rowid)) with
                written := if record then checked.written ++ [old] else checked.written, own := checked.own + 1 })
              (KeyStop.ForeignKeyInvariant profile catalog)
              (oldSteps catalog reached position old (childLinks catalog.foreignKeyLinks position)
                (parentLinks catalog.foreignKeyLinks position) ignore) := by
            cases result : oldSteps catalog reached position old (childLinks catalog.foreignKeyLinks position)
                (parentLinks catalog.foreignKeyLinks position) ignore with
            | error stop =>
              rw [result] at same
              subst stop
              trivial
            | ok checked =>
              rw [result] at same bounded
              have retained := KeyState.holds_of_rows same.1 same.2 good.1.1
              have removed := KeyState.holds_changeRows_sublist
                ((admittedWriteLaws profile).and keysUniqueFacts.laws) retained
                (position := position) (change := fun rows => rows.filter (·.rowid != rowid))
                (fun _ => List.filter_sublist)
              refine ⟨⟨removed, same.2.trans good.1.2⟩, ?_⟩
              change (checked.changeRows position (fun rows => rows.filter (·.rowid != old.rowid))).CounterBound catalog at bounded
              simpa only [KeyState.CounterBound, KeyState.database, KeyState.changeRows, rowidAt] using bounded
          refine ResultHolds.bind phase fun checked checkedGood => ?_
          refine ResultHolds.bind (ResultHolds.foldlM_mem _ (fun acted link member good => ?_) _ checkedGood)
            fun acted good => ?_
          · exact actions link member old acted good
          · first | exact good | exact ResultHolds.bind (programs _ _ _ good) fun _ reached => reached
        · exact good
  · exact good

end Belay.Sqlite.Model
