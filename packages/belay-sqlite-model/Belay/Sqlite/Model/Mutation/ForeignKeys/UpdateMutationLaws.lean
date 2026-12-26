module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
public import Belay.Sqlite.Model.Mutation.ForeignKeys.RowCoverageLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.WorkConditionsLaws
public import Belay.Sqlite.Model.Mutation.Triggers.TriggerRun
public import Belay.Sqlite.Model.Mutation.Writes.RowEngine
import Belay.Sqlite.Model.Catalog.ParentChildLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.DeleteCounterLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.InsertCounterLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.UpdateCheckLaws
import Belay.Sqlite.Model.Mutation.Triggers.ForeignKeyCounterLaws
import Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import Belay.Sqlite.Model.Mutation.Writes.RowEngineInvariantLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.ForeignKeys.WorkConditionsLaws
import all Belay.Sqlite.Model.Mutation.Triggers.TriggerRun
import all Belay.Sqlite.Model.Mutation.Writes.RowEngine
import all Belay.Sqlite.Model.Mutation.Writes.UniqueKeyLookupLaws
import all Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

public section

set_option doc.verso true

/-! The UPDATE row operation and the row engine preserve foreign-key invariants.
The nested counter laws connect the result of each row operation to the next
step of the engine, including deletes during replacement. -/

namespace Belay.Sqlite.Model

/-- For a good input, the actual row UPDATE preserves the foreign-key invariant on
success and the stop contract when comparison, effect coverage and stale-scan conditions
hold, nested programs/actions preserve the invariant, and a continuing BEFORE trigger
retains the captured old row. Missing rows keep the input fact. The target-retention
premise concerns BEFORE execution only; it does not assume final row-reference truth.
Proof sketch: follow the actual checks, retain their result equalities, apply the covered
replacement bound, and compose actual actions and AFTER programs. -/
theorem updateRow_counterBound {profile : Profile} {catalog : Catalog} {nested : NestedRun}
    (frame : RowFrame) (position : Nat) (change : Row → Row) (assigned changed : List Nat) (record : Bool)
    (facts : catalog.ForeignKeyComparisons)
    (covers : ∀ shape, catalog.tableAt position = some shape → RowChange.Covers shape changed change)
    (noStaleScan : ∀ name shape, catalog[position]? = some {name, entry := .table shape} →
      (updateLevel catalog.foreignKeyLinks position name shape changed ≤ 1 ∧
        (shape.rowidAlias.any changed.contains || (shape.withoutRowid && shape.primaryKey.any changed.contains)) = false) →
      ∀ link ∈ (parentLinks catalog.foreignKeyLinks position).filter (·.key.parentChanged shape changed), link.child ≠ position)
    (programs : ∀ time cells state, KeyState.ForeignKeyInvariant profile catalog state →
      ResultHolds (fun pair : KeyState × Bool => KeyState.ForeignKeyInvariant profile catalog pair.1) (KeyStop.ForeignKeyInvariant profile catalog)
        (runPrograms catalog nested frame position time (.update (some assigned)) cells state))
    (actions : ∀ link ∈ parentLinks catalog.foreignKeyLinks position, ∀ old new state,
      KeyState.ForeignKeyInvariant profile catalog state → ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
        (runAction catalog (nested frame.action) link link.key.onUpdate position old (some new) state))
    {state : KeyState} (good : KeyState.ForeignKeyInvariant profile catalog state) (rowid : Int)
    (retainsOld : ∀ old, ((state.database catalog).rowsAt position).find? (·.rowid == rowid) = some old →
      ∀ reached ended, runPrograms catalog nested frame position .before (.update (some assigned))
        ((change old).values ++ old.values) state = .ok (reached, ended) → ended = false →
        old ∈ (reached.database catalog).rowsAt position) :
    ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
      (updateRow catalog catalog.foreignKeyLinks nested frame position change assigned changed record state rowid) := by
  unfold updateRow
  split
  · rename_i old name shape foundOld atObject
    have oldRowid : old.rowid = rowid := beq_iff_eq.mp (List.find?_some (p := fun row : Row => row.rowid == rowid) foundOld)
    obtain ⟨table, present, member, _⟩ := KeyState.foundRow_table foundOld
    have atShape : catalog.tableAt position = some shape := by simp only [Catalog.tableAt_eq, atObject]
    extract_lets new event level children parents moved stale afterOldSteps afterChecks afterAlias
    have stored : ∀ reached before checked : KeyState,
        KeyState.ForeignKeyInvariant profile catalog reached → old ∈ (reached.database catalog).rowsAt position →
        checkedUpdate catalog reached position old new = .ok () → before.rows = reached.rows →
        (if level != 0 then oldSteps catalog reached position old children parents false else pure reached) = .ok before →
        (if level != 0 then newSteps catalog (before.changeRows position (fun rows => rows.filter (·.rowid != rowid)))
          position new children parents true stale changed else pure (before.changeRows position (fun rows => rows.filter (·.rowid != rowid)))) = .ok checked →
        KeyState.ForeignKeyInvariant profile catalog ({ checked with rows := before.rows, written := if record then checked.written ++ [new] else checked.written, own := checked.own + 1 }.changeRows position (fun rows => rows.map fun (row : Row) => if row.rowid == rowid then new else row)) := by
      intro reached before checked reachedGood stillThere passed same oldResult newResult
      let current : Table := {shape, rows := reached.rows.getD position []}
      have currentFound : (reached.database catalog).table position = some current := by
        simp only [Database.table_eq, KeyState.database, atShape, Option.map_some, current]
      have currentMember : old ∈ current.rows := by
        simpa only [Database.rowsAt_eq, currentFound, Option.map_some, Option.getD_some] using stillThere
      have storedImages : checked.images = reached.images := by
        split at oldResult
        · rename_i active
          simp only [active, ite_true] at newResult
          have previous := oldSteps_store catalog reached position old children parents false
          have next := newSteps_store catalog (before.changeRows position (fun rows => rows.filter (·.rowid != rowid)))
            position new children parents true stale changed
          rw [oldResult] at previous
          rw [newResult] at next
          exact next.2.trans previous.2
        · rename_i inactive
          simp only [inactive] at newResult
          cases oldResult
          cases newResult
          rfl
      have ready := updateWrite_holds ((admittedWriteLaws profile).and keysUniqueFacts.laws)
        (other := { checked with rows := before.rows, written := if record then checked.written ++ [new] else checked.written, own := checked.own + 1 }) reachedGood.1.1 passed same oldRowid rfl storedImages
      refine ⟨⟨ready, storedImages.trans reachedGood.1.2⟩, ?_⟩
      have bounded := updateChecks_covered_bound reachedGood facts atObject currentFound change changed (covers shape atShape)
        old currentMember passed (noStaleScan name shape atObject) oldResult (by simpa only [oldRowid] using newResult)
      have tableRows := KeyState.table_rows currentFound
      simpa only [KeyState.CounterBound, KeyState.database, KeyState.changeRows, LiteralData.replaceRow,
        Database.setRows_eq, same, tableRows, oldRowid, new] using bounded
    have afterOldStepsOk : ∀ reached before : KeyState,
        KeyState.ForeignKeyInvariant profile catalog reached → old ∈ (reached.database catalog).rowsAt position →
        checkedUpdate catalog reached position old new = .ok () → before.rows = reached.rows →
        (if level != 0 then oldSteps catalog reached position old children parents false else pure reached) = .ok before →
        ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog) (afterOldSteps before) := by
      intro reached before reachedGood stillThere passed same oldResult
      dsimp only [afterOldSteps]
      have afterNew : ∀ checked,
          (if level != 0 then newSteps catalog (before.changeRows position (fun rows => rows.filter (·.rowid != rowid)))
            position new children parents true stale changed else pure (before.changeRows position (fun rows => rows.filter (·.rowid != rowid)))) = .ok checked →
          ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
            (do
              let state ← parents.foldlM (fun state link => runAction catalog (nested frame.action) link link.key.onUpdate position old (some new) state)
                ({ checked with rows := before.rows, written := if record then checked.written ++ [new] else checked.written, own := checked.own + 1 }.changeRows position (fun rows => rows.map fun (row : Row) => if row.rowid == rowid then new else row))
              return (← runPrograms catalog nested frame position .after event (new.values ++ old.values) state).1) := by
        intro checked newResult
        refine ResultHolds.bind (ResultHolds.foldlM_mem parents (fun state link inside good =>
          actions link (List.mem_filter.mp inside).1 old new state good) _ (stored reached before checked reachedGood stillThere passed same oldResult newResult))
          fun state good => ?_
        exact ResultHolds.bind (programs _ _ _ good) fun _ good => good
      split
      · rename_i active
        have rows := (newSteps_rows catalog (before.changeRows position (fun rows => rows.filter (·.rowid != rowid)))
          position new children parents true stale changed).with_eq
        refine ResultHolds.bind (rows.imp (fun _ pair => pair.2) (fun stop undescribed => undescribed ▸ ⟨trivial, trivial⟩))
          fun checked newResult => afterNew checked ?_
        simpa only [active, ite_true] using newResult
      · rename_i inactive
        exact afterNew _ (by simp only [inactive]; rfl)
    have afterChecksOk : ∀ resumed : Unit, ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog) (afterChecks resumed) := by
      intro _
      dsimp only [afterChecks]
      refine ResultHolds.bind ((programs .before _ _ good).with_eq) fun pair pairGood => ?_
      obtain ⟨reached, ended⟩ := pair
      obtain ⟨reachedGood, ran⟩ := pairGood
      dsimp only
      split
      · exact reachedGood
      · rename_i notEnded
        have stillThere := retainsOld old foundOld reached ended ran (by simpa only [Bool.not_eq_true] using notEnded)
        split
        · rename_i stop failed
          split
          · unfold checkedUpdate at failed
            repeat' (first | split at failed | dsimp only at failed)
            all_goals first | (cases failed; trivial) | cases failed
          · trivial
        · rename_i passed
          split
          · rename_i active
            have rows := (oldSteps_rows catalog reached position old children parents false).with_eq
            refine ResultHolds.bind (rows.imp (fun _ pair => pair) (fun stop undescribed => undescribed ▸ ⟨trivial, trivial⟩))
              fun before pair => afterOldStepsOk reached before reachedGood stillThere passed pair.1 ?_
            simpa only [active, ite_true] using pair.2
          · rename_i inactive
            exact afterOldStepsOk reached reached reachedGood stillThere passed rfl (by simp only [inactive]; rfl)
    have afterAliasOk : ∀ resumed : Unit, ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog) (afterAlias resumed) := by
      intro _
      dsimp only [afterAlias]
      split
      · trivial
      · exact afterChecksOk ()
    split
    · trivial
    · exact afterAliasOk ()
  all_goals exact good

/-- Actual row deletion preserves the foreign-key contract from a good input when the
nested runner, catalog comparisons and generated trigger/action conditions hold for the
matching frame. Proof sketch: discharge the deletion callbacks with trigger/action laws. -/
theorem deleteRow_nested_counter {profile : Profile} {catalog : Catalog} {programs : List Resolved.Program} {nested : NestedRun}
    (keeps : nested.ForeignKeyKeeps profile catalog programs) (frame : RowFrame) (same : frame.programs = programs)
    (facts : catalog.ForeignKeyComparisons) (programSafe : ProgramsForeignKeySafe catalog programs)
    (actionSafe : ActionsForeignKeySafe catalog) (position : Nat) (record ignore fire : Bool)
    {state : KeyState} (good : KeyState.ForeignKeyInvariant profile catalog state) (rowid : Int) :
    ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
      (deleteRow catalog catalog.foreignKeyLinks nested frame position record ignore fire state rowid) :=
  deleteRow_counterBound frame position record ignore fire
    (fun time cells _ good => runPrograms_counterBound keeps frame same programSafe position time .delete cells good)
    (fun link member old _ good => runAction_foreignKeyInvariant keeps frame same actionSafe link
      (by rw [parentLinks_eq] at member; exact (List.mem_filter.mp (List.mem_reverse.mp member)).1) _ (.inl rfl) position old none good)
    (fun link inside key child parent located childAt parentAt =>
      facts.scans link inside position key child parent located childAt parentAt) good rowid

/-- Under the nested deletion conditions, actual REPLACE deletion preserves the
foreign-key contract. Proof sketch: apply deletion with the REPLACE frame and restore
statement-count metadata, which changes neither rows nor the immediate counter. -/
theorem replaceDelete_nested_counter {profile : Profile} {catalog : Catalog} {programs : List Resolved.Program} {nested : NestedRun}
    (keeps : nested.ForeignKeyKeeps profile catalog programs) (frame : RowFrame) (same : frame.programs = programs)
    (facts : catalog.ForeignKeyComparisons) (programSafe : ProgramsForeignKeySafe catalog programs)
    (actionSafe : ActionsForeignKeySafe catalog) (position : Nat)
    {state : KeyState} (good : KeyState.ForeignKeyInvariant profile catalog state) (row : Row) :
    ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
      (replaceDelete catalog catalog.foreignKeyLinks nested frame position state row) :=
  KeyResult.mapState_foreignKeyInvariant (change := fun deleted : KeyState => {deleted with own := state.own}) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (deleteRow_nested_counter keeps {frame with algorithm := some .replace} same facts programSafe actionSafe
      position false false frame.recursive good row.rowid)

/-- Actual row UPDATE preserves the foreign-key contract from a good input when the
nested runner, catalog comparisons, generated trigger/actions, safe change and BEFORE
target frame conditions hold. Proof sketch: use the target frame to retain the captured
row and discharge actual UPDATE's program/action callbacks. -/
theorem updateRow_nested_counter {profile : Profile} {catalog : Catalog} {programs : List Resolved.Program} {nested : NestedRun}
    (keeps : nested.ForeignKeyKeeps profile catalog programs) (frame : RowFrame) (same : frame.programs = programs)
    (facts : catalog.ForeignKeyComparisons) (programSafe : ProgramsForeignKeySafe catalog programs)
    (actionSafe : ActionsForeignKeySafe catalog) (before : nested.BeforeUpdateFrame profile catalog programs)
    (position : Nat) (change : Row → Row) (assigned changed : List Nat) (record : Bool)
    (safe : ForeignKeyUpdateConditions catalog position change changed)
    {state : KeyState} (good : KeyState.ForeignKeyInvariant profile catalog state) (rowid : Int) :
    ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
      (updateRow catalog catalog.foreignKeyLinks nested frame position change assigned changed record state rowid) :=
  updateRow_counterBound frame position change assigned changed record facts safe.cells safe.scans
    (fun time cells _ good => runPrograms_counterBound keeps frame same programSafe position time _ cells good)
    (fun link member old new _ good => runAction_foreignKeyInvariant keeps frame same actionSafe link
      (by rw [parentLinks_eq] at member; exact (List.mem_filter.mp (List.mem_reverse.mp member)).1) _ (.inr rfl) position old (some new) good)
    good rowid (fun old found reached ended ran notEnded => by
      rw [before frame position assigned _ state reached ended same good.admitted ran notEnded]
      exact List.mem_of_find?_eq_some found)

/-- Actual insertion preserves the foreign-key contract from a good input under the
matching frame's nested-run, catalog-comparison and generated trigger/action conditions.
Proof sketch: discharge insertion's callbacks with program and REPLACE deletion laws. -/
theorem insertRow_nested_counter {profile : Profile} {catalog : Catalog} {programs : List Resolved.Program} {nested : NestedRun}
    (keeps : nested.ForeignKeyKeeps profile catalog programs) (frame : RowFrame) (same : frame.programs = programs)
    (facts : catalog.ForeignKeyComparisons) (programSafe : ProgramsForeignKeySafe catalog programs)
    (actionSafe : ActionsForeignKeySafe catalog) (position : Nat) (policy : Resolved.ConflictPolicy)
    (clauses : List Resolved.ConflictClause) (multiWrite record : Bool)
    {state : KeyState} (good : KeyState.ForeignKeyInvariant profile catalog state) (values : List Value) :
    ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
      (insertRow catalog catalog.foreignKeyLinks nested frame position policy clauses multiWrite record state values) :=
  insertRow_counterBound frame position policy clauses multiWrite record facts
    (fun time cells _ good => runPrograms_counterBound keeps frame same programSafe position time .insert cells good)
    (fun _ row good => replaceDelete_nested_counter keeps frame same facts programSafe actionSafe position good row)
    good values

/-- For every fuel, the actual row engine preserves the foreign-key success/stop
contract for matching frames and safe work when catalog comparisons, generated trigger
and action conditions hold and every credited lower-fuel runner has the BEFORE target
frame. Zero fuel is undescribed and imposes nothing. This permits pending violations
inside execution and does not assume the final row-reference atom.
Proof sketch: induct over fuel; the credited induction hypothesis discharges nested
triggers/actions, then fold the actual DELETE, UPDATE or INSERT rows. -/
theorem runRows_foreignKeyKeeps (profile : Profile) (catalog : Catalog) (programs : List Resolved.Program)
    (facts : catalog.ForeignKeyComparisons) (programSafe : ProgramsForeignKeySafe catalog programs)
    (actionSafe : ActionsForeignKeySafe catalog)
    (before : ∀ fuel, (NestedRun.credited (runRows catalog catalog.foreignKeyLinks fuel)).BeforeUpdateFrame profile catalog programs) :
    ∀ fuel, NestedRun.ForeignKeyKeeps profile catalog programs (runRows catalog catalog.foreignKeyLinks fuel)
  | 0 => by intro _ _ _ _ _ _; trivial
  | fuel + 1 => by
    have nested := NestedRun.credited_foreignKeyKeeps (runRows_foreignKeyKeeps profile catalog programs facts programSafe actionSafe before fuel)
    intro frame work state same safe good
    rw [runRows]
    unfold runFocused
    split
    case isFalse =>
      simp only [KeyState.live, good.1.2, Option.bind_none]
      trivial
    cases work with
    | delete position rowids record ignore fire =>
      exact ResultHolds.foldlM (fun _ rowid good =>
        deleteRow_nested_counter nested frame same facts programSafe actionSafe position record ignore fire good rowid) rowids state good
    | update position change assigned changed rowids record =>
      exact ResultHolds.foldlM (fun _ rowid good =>
        updateRow_nested_counter nested frame same facts programSafe actionSafe (before fuel)
          position change assigned changed record safe good rowid) rowids state good
    | insert position rows policy clauses multiWrite record =>
      exact ResultHolds.foldlM (fun _ values good =>
        insertRow_nested_counter nested frame same facts programSafe actionSafe position policy clauses multiWrite record good values) rows state good

/-- For any nested runner and program list with no fired BEFORE UPDATE programs at any
slot, target and assignment list, the BEFORE target frame holds. Proof sketch: the actual empty program
fold returns the original state. This is a sufficient helper; the general frame permits
BEFORE programs that affect other tables or otherwise retain the target rows. -/
theorem NestedRun.beforeUpdateFrame_of_empty {profile : Profile} {catalog : Catalog}
    (programs : List Resolved.Program) (nested : NestedRun)
    (empty : ∀ slot position assigned, ({clock := 0, programs, slot} : RowFrame).fired position .before (.update (some assigned)) = []) :
    nested.BeforeUpdateFrame profile catalog programs := by
  intro frame position assigned cells state reached ended same _ ran _
  have noBefore : frame.fired position .before (.update (some assigned)) = [] := by
    simpa only [RowFrame.fired, same] using empty frame.slot position assigned
  rw [runPrograms_empty noBefore, Except.ok.injEq, Prod.mk.injEq] at ran
  exact congrArg (fun value : KeyState => (value.database catalog).rowsAt position) ran.1.symm

end Belay.Sqlite.Model
