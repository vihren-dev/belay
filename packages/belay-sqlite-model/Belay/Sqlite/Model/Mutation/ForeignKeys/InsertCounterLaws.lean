module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.CountWriteLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.CounterScansLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.LookupLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Mutation.Writes.RowEngine
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import Belay.Sqlite.Model.Mutation.Writes.RowEngineInvariantLaws
import Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws
import Belay.Sqlite.Model.Mutation.Writes.WriteReadinessLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.CountWriteLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.CounterScansLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.ForeignKeys.LookupLaws
import all Belay.Sqlite.Model.Mutation.Writes.RowEngine
import all Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws

public section

set_option doc.verso true

/-! The global counter bound through actual new-row checks and physical insertion. -/

namespace Belay.Sqlite.Model

/-- For every aligned present table, stored new row and link, if the self-parent
shortcut is sound whenever this table is its parent, a successful new-row check without
a stale row implies satisfaction after append. Other parent positions need no shortcut
premise. Proof sketch: existing parent matches remain, and accepted self matches become
ordinary matches in the appended singleton. -/
theorem ForeignKeyLink.newRowSatisfied_append {database : Database} {position : Nat} {parent : Table}
    (present : database.table position = some parent) (aligned : position < database.rows.length)
    (link : ForeignKeyLink) (new : Row) (stored : new.Stored parent.shape.columns)
    (selfSound : ∀ key, link.parent = .located position key → link.SelfLookupSound parent.shape key)
    (checked : newRowSatisfied database position new none [] link = true) :
    link.satisfied (database.setRows position (parent.rows ++ [new])) new = true := by
  cases selected : link.parent with
  | missing => simpa [newRowSatisfied, ForeignKeyLink.satisfied_eq, selected] using checked
  | mismatch other => simpa [newRowSatisfied, ForeignKeyLink.satisfied_eq, selected] using checked
  | located other key =>
    by_cases self : other = position
    · subst other
      have atShape : database.catalog.tableAt position = some parent.shape := by
        obtain ⟨shape, atShape, same⟩ := Option.map_eq_some_iff.mp ((Database.table_eq _ _).symm.trans present)
        subst parent
        exact atShape
      simp only [newRowSatisfied, selected, atShape, beq_self_eq_true, ite_true] at checked
      have staleEmpty : staleRows key none [] = [] := by cases key <;> simp [staleRows]
      simp only [staleEmpty, List.append_nil] at checked
      rw [parentFound_split_self] at checked
      simp only [Bool.or_eq_true] at checked
      rw [ForeignKeyLink.satisfied_append_parent present aligned link key selected]
      rcases checked with null | self | old
      · simp [ForeignKeyLink.satisfied_eq, null]
      · simp [selfSound key selected new stored self]
      · simp [ForeignKeyLink.satisfied_eq, selected, atShape, old]
    · rw [ForeignKeyLink.satisfied_setRows_other link database position _ new (by
        intro target targetKey equal
        rw [selected] at equal
        cases equal
        exact self)]
      cases atShape : database.catalog.tableAt other <;>
        simpa [newRowSatisfied, ForeignKeyLink.satisfied_eq, selected, self, atShape] using checked

/-- For every link list, the total insertion match count equals
{name}`parentDecrements` over its selected parent links with no stale row.
Proof sketch: filter the list by the located parent position; other cases contribute zero. -/
theorem parentInsertionMatches_sum (database : Database) (position : Nat) (new : Row)
    (links : List ForeignKeyLink) :
    (links.map (parentInsertionMatches database position new)).sum =
      parentDecrements database position new none (parentLinks links position) := by
  simp only [parentDecrements, parentLinks_eq, List.map_reverse, List.sum_reverse]
  induction links with
  | nil => rfl
  | cons link rest induction =>
    cases selected : link.parent with
    | missing => simpa [parentInsertionMatches, selected] using induction
    | mismatch other =>
      by_cases same : other = position <;> simpa [parentInsertionMatches, selected, same] using induction
    | located other key =>
      by_cases same : other = position <;> simp [parentInsertionMatches, selected, same, induction]

/-- For every state with the global counter bound, running actual new-row checks
and then appending a stored row preserves the bound on success. Stops satisfy the
stop-bound predicate. Rows must be aligned and stored; the enlarged target table must
have unique rowids and selected keys. Parent scans must agree with lookups, and self-parent
shortcuts must be sound for the selected child links. Either scan flag is allowed.
This phase law covers no stale UPDATE row, actions or triggers. Proof sketch: the global
append equation bounds the new violations by failed child checks; the actual counter
delta pays for those checks and all enabled parent scans. -/
theorem newSteps_append_parent_counterBound {catalog : Catalog} {state : KeyState} {position : Nat} {table : Table}
    (bound : state.CounterBound catalog) (present : (state.database catalog).table position = some table)
    (aligned : position < state.rows.length) (stored : (state.database catalog).RowsStored)
    (new : Row) (newStored : new.Stored table.shape.columns)
    (unique : ({table with rows := table.rows ++ [new]} : Table).KeysUnique (catalog.uniqueKeys position table.shape))
    (distinct : ({table with rows := table.rows ++ [new]} : Table).RowidsDistinct)
    (consistent : ∀ link ∈ catalog.foreignKeyLinks, ∀ key child,
      link.parent = .located position key → (state.database catalog).table link.child = some child →
      link.LookupScanConsistent child.shape table.shape key)
    (selectedUnique : ∀ link ∈ catalog.foreignKeyLinks, ∀ pairs,
      link.parent = .located position (.columns pairs) →
      UniqueKey.ofColumns table.shape.columns (pairs.map Prod.snd) ∈ catalog.uniqueKeys position table.shape)
    (selfSound : ∀ link ∈ childLinks catalog.foreignKeyLinks position, ∀ key,
      link.parent = .located position key → link.SelfLookupSound table.shape key) (scan : Bool) :
    ResultHolds (KeyState.CounterBound catalog) (KeyStop.CounterBound catalog)
      ((fun reached => reached.changeRows position (· ++ [new])) <$>
        newSteps catalog state position new (childLinks catalog.foreignKeyLinks position)
          (parentLinks catalog.foreignKeyLinks position) scan none []) := by
  have appended := Database.foreignKeyViolations_append_parent present aligned stored new newStored
    unique distinct consistent selectedUnique
  rw [parentInsertionMatches_sum] at appended
  have count : (childLinks catalog.foreignKeyLinks position).countP
      (fun link => !link.satisfied ((state.database catalog).setRows position (table.rows ++ [new])) new) ≤
      (childLinks catalog.foreignKeyLinks position).countP
        (fun link => !newRowSatisfied (state.database catalog) position new none [] link) := by
    apply List.countP_mono_left
    intro link member failed
    have sound := ForeignKeyLink.newRowSatisfied_append present aligned link new newStored (selfSound link member)
    cases check : newRowSatisfied (state.database catalog) position new none [] link with
    | false => rfl
    | true => simp [sound check] at failed
  have lower := newSteps_counter_delta catalog state position new
    (childLinks catalog.foreignKeyLinks position) (parentLinks catalog.foreignKeyLinks position) scan none []
  have kept := newSteps_rows catalog state position new
    (childLinks catalog.foreignKeyLinks position) (parentLinks catalog.foreignKeyLinks position) scan none []
  have tableRows : table.rows = state.rows.getD position [] := by
    obtain ⟨shape, _, equal⟩ := Option.map_eq_some_iff.mp ((Database.table_eq _ _).symm.trans present)
    subst table
    rfl
  cases result : newSteps catalog state position new
      (childLinks catalog.foreignKeyLinks position) (parentLinks catalog.foreignKeyLinks position) scan none [] with
  | error stop =>
    rw [result] at kept
    dsimp only [ResultHolds] at kept
    subst stop
    trivial
  | ok reached =>
    rw [result] at kept lower
    dsimp only [ResultHolds] at kept lower
    change (reached.changeRows position (· ++ [new])).CounterBound catalog
    have same : (reached.changeRows position (· ++ [new])).database catalog =
        (state.database catalog).setRows position (table.rows ++ [new]) := by
      simp only [KeyState.changeRows, KeyState.database, Database.setRows_eq, kept, tableRows]
    unfold KeyState.CounterBound
    rw [same]
    change ((_ : Nat) : Int) ≤ reached.counter
    unfold KeyState.CounterBound at bound
    dsimp only [KeyState.database] at appended lower bound count ⊢
    cases scan <;> simp only [Bool.false_eq_true, ite_false, ite_true] at lower <;> omega

/-- For a good input, an admitted row accepted by the actual uniqueness/row checks
and new-key checks gives a good appended state. The checked state must retain the input
rows, and catalog comparisons must hold for future stored values.
Proof sketch: combine the existing admitted-write law with the append counter bound. -/
theorem insertWrite_counterBound {profile : Profile} {catalog : Catalog} {state checked : KeyState} {target : Nat}
    {entry : CatalogTable} (entryFound : catalog.tableAt target = some entry) {current next : Table}
    {proposed : Row} {written : Option Row} (good : KeyState.ForeignKeyInvariant profile catalog state) (facts : catalog.ForeignKeyComparisons)
    (same : checked.rows = state.rows)
    (found : (checked.database catalog).table target = some current)
    (admitted : LiteralData.rowAdmitted current.shape proposed = true)
    (passed : LiteralData.checkedRow (catalog.uniqueKeys target entry)
      { shape := current.shape, rows := current.rows ++ [proposed] } proposed = .ok (next, written))
    (scan : Bool) (newResult : newSteps catalog state target proposed (childLinks catalog.foreignKeyLinks target)
      (parentLinks catalog.foreignKeyLinks target) scan none [] = .ok checked) :
    KeyState.ForeignKeyInvariant profile catalog (checked.changeRows target fun _ => next.rows) := by
  have store := newSteps_store catalog state target proposed (childLinks catalog.foreignKeyLinks target)
    (parentLinks catalog.foreignKeyLinks target) scan none []
  rw [newResult] at store
  have ready := KeyState.holds_of_rows same store.2 good.1.1
  refine ⟨⟨insertWrite_holds ((admittedWriteLaws profile).and keysUniqueFacts.laws) entryFound ready found admitted passed, store.2.trans good.1.2⟩, ?_⟩
  have currentEntry : current.shape = entry := by
    have first := KeyState.table_shape found
    rw [entryFound, Option.some.injEq] at first
    exact first.symm
  have atState : (state.database catalog).table target = some current := by
    simpa only [KeyState.database, same] using found
  obtain ⟨stored, constraints⟩ := LiteralData.checkedRow_passed passed
  subst next
  rw [← currentEntry] at constraints
  have bound := newSteps_append_parent_counterBound good.2 atState
    (KeyState.table_aligned good.admitted.rowsShaped atState) good.admitted.rowsStored proposed
    ((LiteralData.rowAdmitted_iff _ _).mp admitted).2.2.1
    (keysUniqueFacts.constraints _ _ _ constraints) (passed_rowidsDistinct constraints)
    (fun link inside key child located childAt => facts.scans link inside target key child.shape current.shape located
      (KeyState.table_shape childAt) (KeyState.table_shape atState))
    (fun link inside pairs located => facts.unique link inside target pairs current.shape located (KeyState.table_shape atState))
    (fun link inside key located => by
      obtain ⟨inLinks, childAt⟩ := (mem_childLinks_iff _ _ _).mp inside
      exact facts.self link inLinks key current.shape
        (by simpa only [childAt] using located) (by simpa only [childAt] using KeyState.table_shape atState)) scan
  rw [newResult] at bound
  change (checked.changeRows target (· ++ [proposed])).CounterBound catalog at bound
  simpa only [KeyState.CounterBound, KeyState.database, KeyState.changeRows, KeyState.table_rows found] using bound

/-- For any good state and conflict algorithm, the actual failed-row result obeys the
foreign-key success/stop contract. IGNORE keeps the state; FAIL keeps its bound; rollback
keeps the database facts; raw constraint errors require nothing. Proof: inspect the algorithm. -/
theorem failedRow_foreignKeyInvariant {profile : Profile} {catalog : Catalog} {state : KeyState}
    (good : KeyState.ForeignKeyInvariant profile catalog state) (algorithm : ConflictAlgorithm) :
    ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog) (failedRow state algorithm) := by
  cases algorithm <;> first | exact good | exact ⟨good.1.1, good.2⟩ | exact ⟨good.1.1, trivial⟩ | trivial

/-- For any good input, actual insertion preserves the foreign-key success/stop
contract if catalog comparisons hold and actual trigger programs and replacement deletions
preserve it. This includes IGNORE, partial FAIL, REPLACE and undescribed branches.
Proof sketch: compose BEFORE programs and replacement deletions, bind actual new-check
results, prove the accepted append, then compose AFTER programs. -/
theorem insertRow_counterBound {profile : Profile} {catalog : Catalog} {nested : NestedRun}
    (frame : RowFrame) (target : Nat) (policy : Resolved.ConflictPolicy)
    (clauses : List Resolved.ConflictClause) (multiWrite record : Bool)
    (facts : catalog.ForeignKeyComparisons)
    (programs : ∀ time cells state, KeyState.ForeignKeyInvariant profile catalog state →
      ResultHolds (fun pair : KeyState × Bool => KeyState.ForeignKeyInvariant profile catalog pair.1) (KeyStop.ForeignKeyInvariant profile catalog)
        (runPrograms catalog nested frame target time .insert cells state))
    (replacements : ∀ state row, KeyState.ForeignKeyInvariant profile catalog state →
      ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
        (replaceDelete catalog catalog.foreignKeyLinks nested frame target state row))
    {state : KeyState} (holds : KeyState.ForeignKeyInvariant profile catalog state) (values : List Value) :
    ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
      (insertRow catalog catalog.foreignKeyLinks nested frame target policy clauses multiWrite record state values) := by
  unfold insertRow
  split
  · rename_i table found
    extract_lets afterTypes afterAlias
    have afterTypesOk : ∀ resumed : Unit, ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
        (afterTypes resumed) := by
      intro _
      dsimp (config := { zeta := false }) only [afterTypes]
      refine ResultHolds.bind (good := fun reached : KeyState × Bool => KeyState.ForeignKeyInvariant profile catalog reached.1)
        (programs _ _ _ holds) fun reached good => ?_
      obtain ⟨reachedState, ended⟩ := reached
      split
      · exact good
      · split
        · rename_i current currentFound
          extract_lets keys proposed marked replaced afterCount afterClause afterChecks afterBounded
          have good : KeyState.ForeignKeyInvariant profile catalog marked := good
          have afterCountOk : ∀ resumed : Unit, ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
              (afterCount resumed) := by
            intro _
            dsimp only [afterCount]
            refine ResultHolds.bind (ResultHolds.foldlM (good := KeyState.ForeignKeyInvariant profile catalog) (fun reached row held =>
              replacements reached row held) replaced _ good)
                fun deleted deletedGood => ?_
            have rows := (newSteps_rows catalog deleted target proposed (childLinks catalog.foreignKeyLinks target)
              (parentLinks catalog.foreignKeyLinks target) multiWrite none []).with_eq
            refine ResultHolds.bind (rows.imp (fun _ pair => pair) (fun stop undescribed => undescribed ▸ ⟨trivial, trivial⟩))
              fun checked checkedFacts => ?_
            split
            · trivial
            · split
              · rename_i inner innerFound
                split
                · trivial
                · rename_i next written passed
                  split
                  · trivial
                  · rename_i admitted
                    exact ResultHolds.bind (programs _ _ _
                      (KeyState.foreignKeyInvariant_of_rows_counter rfl rfl rfl (insertWrite_counterBound (KeyState.table_shape currentFound)
                        deletedGood facts checkedFacts.1 innerFound (by simpa using admitted) passed multiWrite checkedFacts.2)))
                      fun _ reached => reached
              · trivial
          have afterClauseOk : ∀ resumed : Unit, ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
              (afterClause resumed) := by
            intro _
            dsimp only [afterClause]
            split
            · exact failedRow_foreignKeyInvariant good _
            · split
              · trivial
              · exact afterCountOk ()
          have afterChecksOk : ∀ resumed : Unit, ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
              (afterChecks resumed) := by
            intro _
            dsimp only [afterChecks]
            split
            · exact failedRow_foreignKeyInvariant good _
            · split
              · split
                · exact good
                · trivial
              · exact afterClauseOk ()
          have afterBoundedOk : ∀ resumed : Unit, ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
              (afterBounded resumed) := by
            intro _
            dsimp only [afterBounded]
            split
            · exact failedRow_foreignKeyInvariant good _
            · split
              · trivial
              · exact afterChecksOk ()
          split
          · split <;> trivial
          · exact afterBoundedOk ()
        · trivial
    have afterAliasOk : ∀ resumed : Unit, ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
        (afterAlias resumed) := by
      intro _
      dsimp only [afterAlias]
      split
      · trivial
      · exact afterTypesOk ()
    split
    · trivial
    · exact afterAliasOk ()
  · trivial

end Belay.Sqlite.Model
