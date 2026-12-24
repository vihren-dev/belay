module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
public import Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws
public import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
public import Belay.Sqlite.Model.Mutation.Writes.RowEngine
import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import Belay.Sqlite.Model.Mutation.Writes.FocusLaws
import Belay.Sqlite.Model.Mutation.Writes.RowEngineStepLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.Triggers.TriggerRun
import all Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws
import all Belay.Sqlite.Model.Mutation.Writes.RowEngine
import all Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

public section

set_option doc.verso true

/-! The insert of a row keeps the invariant of the row engine for an atom (ADR 0022, D3,
slices 2 and 3): a failed constraint skips the row or stops with the state, REPLACE deletes rows,
and the write stores the table that {lit}`LiteralData.checkedRow` passed, which passed the
constraints with the unique keys of the written position. -/

namespace Belay.Sqlite.Model

variable {invariant : Database → Prop}

/-- For every invariant, catalog, state and algorithm: if the state satisfies {name}`KeyState.Holds`,
the result of {name}`failedRow` keeps the invariant of the row engine. Proof sketch: IGNORE keeps
the state, FAIL and ROLLBACK stop with it, and the other algorithms carry no state. -/
theorem failedRow_holds {catalog : Catalog} {state : KeyState} (holds : state.Holds invariant catalog)
    (algorithm : ConflictAlgorithm) :
    ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog) (failedRow state algorithm) := by
  cases algorithm <;> first | exact holds | trivial

/-- For every invariant with {name}`WriteLaws`, catalog, state, target, entry, two tables, row and written
row: if the state satisfies {name}`KeyState.Holds`, the catalog has the entry at the target, the database
of the state has the first table at the target, the row is admitted for the shape of the first table
({name}`LiteralData.rowAdmitted`), and {name}`LiteralData.checkedRow` with the keys of the entry passes the
table with the row appended and gives the second table, then the state with the second table's rows at
the target satisfies {name}`KeyState.Holds`. This is the write of {name}`insertRow`. Proof sketch: the first
table is the entry of the catalog with the rows of the state at the target ({name}`KeyState.table_shape`,
{name}`KeyState.table_rows`), the checked table passed {name}`LiteralData.constraints` and
{name}`LiteralData.rowidsDistinct` for the keys of the entry ({name}`LiteralData.checkedRow_passed`), and
each of its rows is a row of the state or the admitted row; that is the write of {name}`WriteLaws`. -/
theorem insertWrite_holds (laws : WriteLaws invariant) {catalog : Catalog} {state : KeyState} {target : Nat}
    {entry : CatalogTable} (entryFound : catalog.tableAt target = some entry) {current next : Table}
    {proposed : Row} {written : Option Row} (holds : state.Holds invariant catalog)
    (found : (state.database catalog).table target = some current)
    (admitted : LiteralData.rowAdmitted current.shape proposed = true)
    (passed : LiteralData.checkedRow (catalog.uniqueKeys target entry)
      { shape := current.shape, rows := current.rows ++ [proposed] } proposed = .ok (next, written)) :
    (state.changeRows target fun _ => next.rows).Holds invariant catalog := by
  have currentEntry : current.shape = entry := by
    have first := KeyState.table_shape found
    rw [entryFound, Option.some.injEq] at first
    exact first.symm
  have currentRows := KeyState.table_rows found
  obtain ⟨stored, checked⟩ := LiteralData.checkedRow_passed passed
  subst stored
  rw [currentEntry] at checked
  refine KeyState.holds_write laws holds found ?_ ?_
  · rw [currentEntry]
    exact checked
  · intro row member
    rw [← currentRows]
    simp only [List.mem_append, List.mem_singleton] at member ⊢
    rcases member with old | same
    · exact .inl old
    · exact .inr (same ▸ admitted)

/-- For every invariant with {name}`WriteLaws`, catalog, links, nested run, frame, target, state and
row: if the nested run keeps the invariant ({name}`NestedRun.Keeps`) and the state satisfies
{name}`KeyState.Holds`, the result of {name}`replaceDelete` keeps the invariant. Proof sketch:
{name}`deleteRow_holds`, and the count of own rows that {name}`replaceDelete` restores is no row
({name}`KeyResult.mapState_holds`). -/
theorem replaceDelete_holds (laws : WriteLaws invariant) {catalog : Catalog} {links : List ForeignKeyLink}
    {nested : NestedRun} (keeps : nested.Keeps invariant catalog) (frame : RowFrame) (target : Nat) {state : KeyState}
    (holds : state.Holds invariant catalog) (row : Row) :
    ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
      (replaceDelete catalog links nested frame target state row) :=
  KeyResult.mapState_holds (change := fun deleted : KeyState => { deleted with own := state.own }) (fun _ => rfl) (fun _ => rfl)
    (deleteRow_holds laws keeps { frame with algorithm := some .replace } target
      false false frame.recursive holds row.rowid)

/-- For every invariant with {name}`WriteLaws`, catalog, links, nested run, frame, target, policy, clauses, flags, state and
values: if the nested run keeps the invariant ({name}`NestedRun.Keeps`) and the state
satisfies {name}`KeyState.Holds`, the result of {name}`insertRow` keeps the invariant.
Proof sketch: the join points of the definition are proved in turn, from the last: the programs
keep the invariant ({name}`runPrograms_holds`), a failed constraint is
{name}`failedRow_holds`, DO NOTHING keeps the state, the rows that REPLACE deletes are
{name}`replaceDelete_holds`, the foreign-key steps keep the rows ({name}`newSteps_store`), and the
write is {name}`insertWrite_holds`. -/
theorem insertRow_holds (laws : WriteLaws invariant) {catalog : Catalog} {links : List ForeignKeyLink} {nested : NestedRun}
    (keeps : nested.Keeps invariant catalog) (frame : RowFrame) (target : Nat) (policy : Resolved.ConflictPolicy)
    (clauses : List Resolved.ConflictClause) (multiWrite record : Bool) {state : KeyState}
    (holds : state.Holds invariant catalog) (values : List Value) :
    ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
      (insertRow catalog links nested frame target policy clauses multiWrite record state values) := by
  unfold insertRow
  split
  · rename_i table found
    extract_lets afterTypes afterAlias
    have afterTypesOk : ∀ resumed : Unit, ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
        (afterTypes resumed) := by
      intro _
      dsimp (config := { zeta := false }) only [afterTypes]
      refine ResultHolds.bind (good := fun reached : KeyState × Bool => reached.1.Holds invariant catalog)
        (runPrograms_holds keeps _ _ _ _ _ holds) fun reached good => ?_
      obtain ⟨reachedState, ended⟩ := reached
      split
      · exact good
      · split
        · rename_i current currentFound
          extract_lets keys proposed marked replaced afterCount afterClause afterChecks afterBounded
          have good : marked.Holds invariant catalog := good
          have afterCountOk : ∀ resumed : Unit, ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
              (afterCount resumed) := by
            intro _
            dsimp only [afterCount]
            refine ResultHolds.bind (ResultHolds.foldlM (good := KeyState.Holds invariant catalog) (fun reached row held =>
              replaceDelete_holds laws keeps frame target held row) replaced _ good)
                fun deleted deletedGood => ?_
            refine ResultHolds.bind ((newSteps_store _ _ _ _ _ _ _ _ _).holds_of_rows deletedGood)
              fun checked checkedGood => ?_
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
                    exact ResultHolds.bind (runPrograms_holds keeps _ _ _ _ _
                      (KeyState.holds_of_rows rfl rfl (insertWrite_holds laws (KeyState.table_shape currentFound)
                        checkedGood innerFound (by simpa using admitted) passed)))
                      fun _ reached => reached
              · trivial
          have afterClauseOk : ∀ resumed : Unit, ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
              (afterClause resumed) := by
            intro _
            dsimp only [afterClause]
            split
            · exact failedRow_holds good _
            · split
              · trivial
              · exact afterCountOk ()
          have afterChecksOk : ∀ resumed : Unit, ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
              (afterChecks resumed) := by
            intro _
            dsimp only [afterChecks]
            split
            · exact failedRow_holds good _
            · split
              · split
                · exact good
                · trivial
              · exact afterClauseOk ()
          have afterBoundedOk : ∀ resumed : Unit, ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
              (afterBounded resumed) := by
            intro _
            dsimp only [afterBounded]
            split
            · exact failedRow_holds good _
            · split
              · trivial
              · exact afterChecksOk ()
          split
          · split <;> trivial
          · exact afterBoundedOk ()
        · trivial
    have afterAliasOk : ∀ resumed : Unit, ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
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

/-! The update of a row keeps the invariant of the row engine for an atom
(ADR 0022, D3, slices 2 and 3): {lit}`checkedUpdate` checks the constraints of the table with the
old row replaced, over the state that the {lit}`BEFORE UPDATE` programs left, and the update
writes that table, as the foreign-key steps between them keep the rows. -/

/-- For every catalog, state, position, two rows and table: if {name}`checkedUpdate` passes and the
database of the state has the table at the position, the table with the old row replaced by the new
row ({name}`LiteralData.replaceRow`) passes the checks of a write ({name}`LiteralData.constraints` with the
unique keys of the position, and {name}`LiteralData.rowidsDistinct`), and the new row is admitted for
the entry of the table ({name}`LiteralData.rowAdmitted`). Proof sketch: the check is
{name}`LiteralData.checkedRow` of that table, which passed ({name}`LiteralData.checkedRow_passed`), followed
by the test of the new row. -/
theorem checkedUpdate_ok {catalog : Catalog} {state : KeyState} {position : Nat} {old new : Row} {table : Table}
    (ok : checkedUpdate catalog state position old new = .ok ()) (found : (state.database catalog).table position = some table) :
    (LiteralData.constraints (catalog.uniqueKeys position table.shape) (LiteralData.replaceRow table old new) &&
      LiteralData.rowidsDistinct (LiteralData.replaceRow table old new)) = true ∧
      LiteralData.rowAdmitted table.shape new = true := by
  unfold checkedUpdate at ok
  rw [found] at ok
  dsimp only at ok
  split at ok
  · cases ok
  · split at ok
    · rename_i reached passed
      obtain ⟨stored, written⟩ := reached
      split at ok
      · rename_i admitted
        exact ⟨(LiteralData.checkedRow_passed passed).2, admitted⟩
      · cases ok
    · cases ok

/-- For every catalog, state, position and two rows: if {name}`checkedUpdate` passes, the database of the
state has a table at the position. Proof sketch: without a table the check is undescribed. -/
theorem checkedUpdate_found {catalog : Catalog} {state : KeyState} {position : Nat} {old new : Row}
    (ok : checkedUpdate catalog state position old new = .ok ()) : ∃ table, (state.database catalog).table position = some table := by
  unfold checkedUpdate at ok
  cases found : (state.database catalog).table position with
  | some table => exact ⟨table, rfl⟩
  | none => rw [found] at ok; cases ok

/-- For every invariant, catalog, state, position, two rows and stop: if {name}`checkedUpdate` fails with
the stop, the stop satisfies {name}`KeyStop.Holds`: it carries no state. Proof sketch: each
failure is an error of the statement or undescribed. -/
theorem checkedUpdate_error {catalog : Catalog} {state : KeyState} {position : Nat} {old new : Row} {stop : KeyStop}
    (failed : checkedUpdate catalog state position old new = .error stop) : stop.Holds invariant catalog := by
  unfold checkedUpdate at failed
  repeat' (first | split at failed | dsimp only at failed)
  all_goals first | (cases failed; trivial) | cases failed

/-- For every invariant with {name}`WriteLaws`, catalog, three states, position, two rows and rowid: if the first state satisfies
{name}`KeyState.Holds`, {name}`checkedUpdate` passes over it, the second and the third state
have its rows, the third state has its images, and the old row has the rowid, then the third state with the row of the rowid
replaced by the new row ({name}`KeyState.changeRows`) satisfies {name}`KeyState.Holds`.
This is the write of {name}`updateRow`. Proof sketch: the database of the state has a table at the position
({name}`checkedUpdate_found`), and the written table is the table that
{name}`checkedUpdate_ok` checked, and each of its rows is a row of the state or the new row, which is
admitted; that is the write of {name}`WriteLaws`. -/
theorem updateWrite_holds (laws : WriteLaws invariant) {catalog : Catalog} {state before other : KeyState} {position : Nat} {old new : Row}
    {rowid : Int} (holds : state.Holds invariant catalog) (passed : checkedUpdate catalog state position old new = .ok ())
    (rows : before.rows = state.rows) (oldRowid : old.rowid = rowid) (otherRows : other.rows = before.rows)
    (images : other.images = state.images) :
    (other.changeRows position fun rows => rows.map fun row => if row.rowid == rowid then new else row).Holds invariant catalog := by
  refine KeyState.holds_of_rows (other := state.changeRows position fun rows =>
    rows.map fun row => if row.rowid == rowid then new else row) (by simp only [KeyState.changeRows, otherRows, rows]) images ?_
  obtain ⟨table, found⟩ := checkedUpdate_found passed
  obtain ⟨checked, admitted⟩ := checkedUpdate_ok passed found
  unfold LiteralData.replaceRow at checked
  rw [KeyState.table_rows found, oldRowid] at checked
  refine KeyState.holds_write laws holds found checked fun row member => ?_
  obtain ⟨original, originalMember, replaced⟩ := List.mem_map.mp member
  split at replaced
  · exact .inr (replaced ▸ admitted)
  · exact .inl (replaced ▸ originalMember)

/-- For every invariant with {name}`WriteLaws`, catalog, links, nested run, frame, position, change, positions, flag, state and
rowid: if the nested run keeps the invariant ({name}`NestedRun.Keeps`) and the state
satisfies {name}`KeyState.Holds`, the result of {name}`updateRow` keeps the invariant.
Proof sketch: the join points of the definition are proved in turn, from the last: the programs
keep the invariant ({name}`runPrograms_holds`), a failed check carries no state
({name}`checkedUpdate_error`), the foreign-key steps keep the rows ({name}`oldSteps_store`,
{name}`newSteps_store`), the write is {name}`updateWrite_holds`, and each action keeps the
invariant ({name}`runAction_holds`). -/
theorem updateRow_holds (laws : WriteLaws invariant) {catalog : Catalog} {links : List ForeignKeyLink} {nested : NestedRun}
    (keeps : nested.Keeps invariant catalog) (frame : RowFrame) (position : Nat) (change : Row → Row)
    (assigned changed : List Nat) (record : Bool) {state : KeyState} (holds : state.Holds invariant catalog) (rowid : Int) :
    ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
      (updateRow catalog links nested frame position change assigned changed record state rowid) := by
  unfold updateRow
  split
  · rename_i old name shape foundOld _
    have oldRowid : old.rowid = rowid := beq_iff_eq.mp (List.find?_some (p := fun row : Row => row.rowid == rowid) foundOld)
    extract_lets new event level children parents moved stale afterOldSteps afterChecks afterAlias
    have afterOldStepsOk : ∀ reached before : KeyState, reached.Holds invariant catalog →
        checkedUpdate catalog reached position old new = .ok () → before.rows = reached.rows ∧ before.images = reached.images →
        ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog) (afterOldSteps before) := by
      intro reached before good passed same
      dsimp only [afterOldSteps]
      have stored := fun (checked : KeyState) (images : checked.images = before.images) => ResultHolds.foldlM (fun acted link good =>
          runAction_holds (keeps frame.action) link link.key.onUpdate position old (some new) good) parents _
        (updateWrite_holds laws (other := { checked with rows := before.rows, written := if record = true then checked.written ++ [new] else checked.written, own := checked.own + 1 }) good passed same.1
          oldRowid rfl (images.trans same.2))
      split
      · exact ResultHolds.bind ((newSteps_store _ _ _ _ _ _ _ _ _).imp
          (fun _ facts => facts.2) fun _ undescribed => undescribed ▸ trivial) fun checked images =>
          ResultHolds.bind (stored checked images) fun _ good =>
            ResultHolds.bind (runPrograms_holds keeps _ _ _ _ _ good) fun _ reached => reached
      · exact ResultHolds.bind (good := fun checked : KeyState => checked.images = before.images) rfl fun checked images =>
          ResultHolds.bind (stored checked images) fun _ good =>
            ResultHolds.bind (runPrograms_holds keeps _ _ _ _ _ good) fun _ reached => reached
    have afterChecksOk : ∀ resumed : Unit, ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
        (afterChecks resumed) := by
      intro _
      dsimp only [afterChecks]
      refine ResultHolds.bind (good := fun reached : KeyState × Bool => reached.1.Holds invariant catalog)
        (runPrograms_holds keeps _ _ _ _ _ holds) fun reached good => ?_
      obtain ⟨reachedState, ended⟩ := reached
      split
      · exact good
      · split
        · rename_i stop failed
          split
          · exact checkedUpdate_error failed
          · trivial
        · rename_i passed
          split
          · exact ResultHolds.bind (good := fun before : KeyState => before.rows = reachedState.rows ∧ before.images = reachedState.images)
              ((oldSteps_store _ _ _ _ _ _ _).imp (fun _ kept => kept) fun _ undescribed => undescribed ▸ trivial)
              fun before same => afterOldStepsOk reachedState before good passed same
          · exact afterOldStepsOk reachedState reachedState good passed ⟨rfl, rfl⟩
    have afterAliasOk : ∀ resumed : Unit, ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
        (afterAlias resumed) := by
      intro _
      dsimp only [afterAlias]
      split
      · trivial
      · exact afterChecksOk ()
    split
    · trivial
    · exact afterAliasOk ()
  all_goals exact holds

/-! Preservation across a row operation and every nested write (ADR 0022, D3). -/

/-- For every invariant with {name}`WriteLaws`, catalog, links and fuel: {name}`runRows` keeps the
invariant of the row engine ({name}`NestedRun.Keeps`). Proof sketch: induction on the fuel;
without fuel the work is undescribed; with fuel, the rows of the work run in a fold of
{name}`deleteRow_holds`, {name}`updateRow_holds` or {name}`insertRow_holds`, whose nested writes
run with one less fuel and keep the invariant by induction. -/
theorem runRows_holds (laws : WriteLaws invariant) (catalog : Catalog) (links : List ForeignKeyLink) :
    ∀ fuel, NestedRun.Keeps invariant catalog (runRows catalog links fuel) := by
  intro fuel
  induction fuel generalizing catalog links with
  | zero => exact fun _ _ _ _ => trivial
  | succ fuel ih =>
    rw [runRows]
    apply runFocused_keeps
    intro catalog links frame work state holds
    have nested := NestedRun.credited_keeps (ih catalog links)
    cases work with
    | delete position rowids record ignore fire =>
      simp only [runLocalRows]
      exact ResultHolds.foldlM (fun reached rowid held =>
        deleteRow_holds laws nested frame position record ignore fire held rowid) rowids state holds
    | update position change assigned changed rowids record =>
      simp only [runLocalRows]
      exact ResultHolds.foldlM (fun reached rowid held =>
        updateRow_holds laws nested frame position change assigned changed record held rowid) rowids state holds
    | insert position rows policy clauses multiWrite record =>
      simp only [runLocalRows]
      exact ResultHolds.foldlM (fun reached values held =>
        insertRow_holds laws nested frame position policy clauses multiWrite record held values) rows state holds

end Belay.Sqlite.Model
