module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
public import Belay.Sqlite.Model.Mutation.Triggers.TriggerRun
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.Triggers.TriggerRun

public section

set_option doc.verso true

/-! The trigger programs of a row keep the invariant of the row engine for an atom (ADR 0022, D3,
slices 2 and 3), when their nested writes keep it: a step of a program writes only through the
nested run, a SELECT and a {lit}`RAISE` keep the rows, and a FAIL or ROLLBACK {lit}`RAISE` stops
with the state. -/

namespace Belay.Sqlite.Model

/-- For the given invariant, catalog and nested run of the row engine: from every frame, work and state
that satisfies {name}`KeyState.Holds`, the nested run holds the invariant: a success
satisfies {name}`KeyState.Holds` and a stop {name}`KeyStop.Holds`. -/
def NestedRun.Keeps (invariant : Database → Prop) (catalog : Catalog) (nested : NestedRun) : Prop :=
  ∀ frame work state, state.Holds invariant catalog →
    ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog) (nested frame work state)

/-- For the given invariant, catalog and result of a step of a program: a success has a state that
satisfies {name}`KeyState.Holds`, whether or not the step ended the row, and a stop
satisfies {name}`KeyStop.Holds`. -/
def ProgramResult.Holds (invariant : Database → Prop) (catalog : Catalog) (result : Except KeyStop (KeyState × Bool)) : Prop :=
  ResultHolds (fun reached : KeyState × Bool => reached.1.Holds invariant catalog) (KeyStop.Holds invariant catalog) result

/-- For every invariant, catalog, state and kind of {lit}`RAISE`: if the state satisfies
{name}`KeyState.Holds`, the result of {name}`raiseEffect` satisfies
{name}`ProgramResult.Holds`. Proof sketch: IGNORE keeps the state, ABORT keeps no state,
and FAIL and ROLLBACK stop with the state. -/
theorem raiseEffect_holds {invariant} {catalog : Catalog} {state : KeyState} (holds : state.Holds invariant catalog)
    (kind : Syntax.RaiseKind) : ProgramResult.Holds invariant catalog (raiseEffect state kind) := by
  cases kind <;> first | exact holds | trivial

/-- For every invariant, catalog, nested run, frame, cells, state and step of a program: if the nested run
keeps the invariant ({name}`NestedRun.Keeps`) and the state satisfies
{name}`KeyState.Holds`, the result of {name}`runStep` satisfies
{name}`ProgramResult.Holds`. Proof sketch: a write is the nested run, whose state
{name}`KeyState.enterStep` changes only in fields that the database does not read; a SELECT
keeps the rows or stops with an error; a {lit}`RAISE` is {name}`raiseEffect_holds`. -/
theorem runStep_holds {invariant} {catalog : Catalog} {nested : NestedRun} (keeps : nested.Keeps invariant catalog)
    (frame : RowFrame) (cells : List Value) {state : KeyState} (holds : state.Holds invariant catalog)
    (step : Resolved.Step) : ProgramResult.Holds invariant catalog (runStep catalog nested frame cells state step) := by
  cases step with
  | raise filter arms otherwise =>
    simp only [runStep]
    split
    · exact raiseEffect_holds holds _
    · exact holds
  | query query subqueries =>
    simp only [runStep]
    repeat' (first | split | dsimp only)
    all_goals first | trivial | exact holds
  | insert | update | delete =>
    simp only [runStep]
    unfold ProgramResult.Holds
    repeat' (first | split | dsimp only)
    all_goals first | trivial | exact ResultHolds.bind (keeps _ _ _ holds) fun _ reached => reached

/-- For every invariant, catalog, nested run, frame, table position and state: if the nested run keeps
the invariant ({name}`NestedRun.Keeps`) and the state satisfies {name}`KeyState.Holds`, the
result of {name}`enterProgram` is a success, which holds no property, or a stop that satisfies
{name}`KeyStop.Holds`. Proof sketch: the result maps the result of the nested run of no rows,
which holds the invariant, and drops its state. -/
theorem enterProgram_holds {invariant} {catalog : Catalog} {nested : NestedRun} (keeps : nested.Keeps invariant catalog)
    (frame : RowFrame) (table : Nat) {state : KeyState} (holds : state.Holds invariant catalog) :
    ResultHolds (fun _ : Unit => True) (KeyStop.Holds invariant catalog) (enterProgram nested frame table state) :=
  ResultHolds.map (keeps frame (.delete table [] false false false) state holds) fun _ _ => trivial

/-- For every invariant, catalog, nested run, frame, cells, state and program: if the nested run keeps the
invariant ({name}`NestedRun.Keeps`) and the state satisfies {name}`KeyState.Holds`, the
result of {name}`runProgram` satisfies {name}`ProgramResult.Holds`. Proof sketch: a program
that the frame runs already, with recursive triggers off, keeps the state; otherwise the entry of
the frame ({name}`enterProgram_holds`) changes no state, a program whose condition is not true
keeps the state, each step of the fold keeps the invariant ({name}`runStep_holds`), and a step
after the end of the row keeps the state. -/
theorem runProgram_holds {invariant} {catalog : Catalog} {nested : NestedRun} (keeps : nested.Keeps invariant catalog)
    (frame : RowFrame) (cells : List Value) {state : KeyState} (holds : state.Holds invariant catalog)
    (program : Resolved.Program) : ProgramResult.Holds invariant catalog (runProgram catalog nested frame cells state program) := by
  unfold runProgram ProgramResult.Holds
  split
  · exact holds
  · refine ResultHolds.bind (enterProgram_holds keeps frame program.table holds) fun _ _ => ?_
    split
    · exact holds
    · refine ResultHolds.foldlM (good := fun reached : KeyState × Bool => reached.1.Holds invariant catalog)
        (fun reached step good => ?_) _ (state, false) holds
      obtain ⟨reachedState, ended⟩ := reached
      dsimp only
      split
      · exact good
      · exact runStep_holds keeps _ cells good step

/-- For every invariant, catalog, nested run, frame, table, time, event, cells and state: if the nested run
keeps the invariant ({name}`NestedRun.Keeps`) and the state satisfies
{name}`KeyState.Holds`, the result of {name}`runPrograms` satisfies
{name}`ProgramResult.Holds`. Proof sketch: a fold of {name}`runProgram_holds`. -/
theorem runPrograms_holds {invariant} {catalog : Catalog} {nested : NestedRun} (keeps : nested.Keeps invariant catalog)
    (frame : RowFrame) (table : Nat) (time : Syntax.TriggerTime) (event : Resolved.TriggerEvent) (cells : List Value)
    {state : KeyState} (holds : state.Holds invariant catalog) :
    ProgramResult.Holds invariant catalog (runPrograms catalog nested frame table time event cells state) := by
  unfold runPrograms
  refine ResultHolds.foldlM (good := fun reached : KeyState × Bool => reached.1.Holds invariant catalog)
    (fun reached program good => ?_) _ (state, false) holds
  obtain ⟨reachedState, ended⟩ := reached
  dsimp only
  split
  · exact good
  · exact runProgram_holds keeps frame cells good program

/-- For any frame with no fired programs at the given table, time and event, running
programs returns the input state and does not end the row. Proof sketch: the fold is empty. -/
theorem runPrograms_empty {catalog : Catalog} {nested : NestedRun} {frame : RowFrame}
    {table : Nat} {time : Syntax.TriggerTime} {event : Resolved.TriggerEvent} {cells : List Value}
    (empty : frame.fired table time event = []) (state : KeyState) :
    runPrograms catalog nested frame table time event cells state = .ok (state,false) := by
  simp only [runPrograms, empty, List.foldlM_nil]
  rfl

/-- A nested run preserves the invariant at any frame and work item.
Proof sketch: specialize the preservation hypothesis to the given input state. -/
theorem NestedRun.Keeps.apply {invariant : Database → Prop} {catalog : Catalog} {nested : NestedRun}
    (keeps : NestedRun.Keeps invariant catalog nested) (frame : RowFrame) (work : RowWork)
    (state : KeyState) (holds : state.Holds invariant catalog) :
    ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog) (nested frame work state) :=
  keeps frame work state holds

/-! The counts of the row engine keep its invariant for an atom (ADR 0022, D3; ADR 0024, D2): the
counts of a state are no rows, so a change of the counts of a result keeps the invariant, and so
does {lit}`NestedRun.credited` of a nested run that keeps it. -/

variable {invariant : Database → Prop}

/-- For every invariant, catalog, change of states and result of the row engine: if the change keeps the
rows and images of a state, and the result keeps the invariant of the row engine (a success satisfies
{name}`KeyState.Holds` and a stop {name}`KeyStop.Holds`), then {name}`KeyResult.mapState` of the
result keeps it. Proof sketch: a success and a stop that keeps its rows carry the state with the same
rows ({name}`KeyState.holds_of_rows`), and a stop with an error or without a state requires nothing. -/
theorem KeyResult.mapState_holds {catalog : Catalog} {change : KeyState → KeyState}
    (rowsKept : ∀ state, (change state).rows = state.rows) (imagesKept : ∀ state, (change state).images = state.images)
    {result : Except KeyStop KeyState}
    (holds : ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog) result) :
    ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog) (KeyResult.mapState change result) := by
  cases result with
  | ok state => exact KeyState.holds_of_rows (rowsKept state) (imagesKept state) holds
  | error stop =>
    cases stop with
    | error reason state => trivial
    | stopped algorithm state => exact KeyState.holds_of_rows (rowsKept state) (imagesKept state) holds
    | undescribed => trivial

/-- For every invariant, catalog and nested run: if the nested run keeps the invariant
({name}`NestedRun.Keeps`), so does {name}`NestedRun.credited` of it. Proof sketch: the counts of a
state are no rows, so the nested run starts in a state with the rows of the state around it
({name}`KeyState.holds_of_rows`), and its result keeps them ({name}`KeyResult.mapState_holds`). -/
theorem NestedRun.credited_keeps {catalog : Catalog} {nested : NestedRun} (keeps : nested.Keeps invariant catalog) :
    (NestedRun.credited nested).Keeps invariant catalog := fun frame work state holds => by
  have ran := keeps frame work { state with own := 0 } (KeyState.holds_of_rows rfl rfl holds)
  unfold NestedRun.credited
  dsimp only
  cases result : nested frame work { state with own := 0 } with
  | error stop =>
    rw [result] at ran
    exact KeyResult.mapState_holds (change := fun reached : KeyState =>
      { reached with own := state.own, inserted := state.inserted }) (fun _ => rfl) (fun _ => rfl) ran
  | ok reached =>
    rw [result] at ran
    exact KeyState.holds_of_rows rfl rfl ran

/-! Trigger programs adjust row credits between nested writes. The foreign key
proofs use these laws to carry the counter bound across those adjustments. -/

/-- For every state change that retains rows and FK counter, mapping it over a row-engine
result retains the counter bound on success and FAIL states. Other stops impose nothing.
Proof sketch: inspect the result and apply {name}`KeyState.CounterBound.of_rows_counter`. -/
theorem KeyResult.mapState_counterBound {catalog : Catalog} {change : KeyState → KeyState}
    (rows : ∀ state, (change state).rows = state.rows)
    (counter : ∀ state, (change state).counter = state.counter) {result : Except KeyStop KeyState}
    (bound : ResultHolds (KeyState.CounterBound catalog) (KeyStop.CounterBound catalog) result) :
    ResultHolds (KeyState.CounterBound catalog) (KeyStop.CounterBound catalog) (KeyResult.mapState change result) := by
  cases result with
  | ok state => exact bound.of_rows_counter (rows state) (counter state)
  | error stop =>
    cases stop with
    | error reason state => trivial
    | undescribed => trivial
    | stopped algorithm state =>
      cases algorithm with
      | fail => exact bound.of_rows_counter (rows state) (counter state)
      | rollback => trivial

/-- For a fixed catalog, input condition and nested runner, every permitted frame/work/input
with the counter bound gives a success or FAIL state with that bound. Disallowed work requires
nothing. Conditions read the input database, not bookkeeping fields. Use this as the nested
induction contract; raw work can claim an incorrect changed-column list, so it needs explicit
input conditions before FK phase laws can establish the bound. -/
def NestedRun.CounterKeeps (catalog : Catalog) (allowed : RowFrame → RowWork → Database → Prop)
    (nested : NestedRun) : Prop :=
  ∀ frame work state, allowed frame work (state.database catalog) → state.CounterBound catalog →
    ResultHolds (KeyState.CounterBound catalog) (KeyStop.CounterBound catalog) (nested frame work state)

/-- For every input condition and nested runner that keeps the counter bound under it, the
credited wrapper keeps the bound under the same condition. Proof sketch: resetting and
restoring statement counts changes neither the input database nor the immediate FK counter,
on success or on a stop. -/
theorem NestedRun.credited_counterKeeps {catalog : Catalog} {nested : NestedRun}
    {allowed : RowFrame → RowWork → Database → Prop}
    (keeps : nested.CounterKeeps catalog allowed) : (NestedRun.credited nested).CounterKeeps catalog allowed := by
  intro frame work state met bound
  have ran := keeps frame work { state with own := 0 } met (bound.of_rows_counter rfl rfl)
  unfold NestedRun.credited
  dsimp only
  cases result : nested frame work { state with own := 0 } with
  | error stop =>
    rw [result] at ran
    exact KeyResult.mapState_counterBound (change := fun reached : KeyState =>
      { reached with own := state.own, inserted := state.inserted }) (fun _ => rfl) (fun _ => rfl) ran
  | ok reached =>
    rw [result] at ran
    exact ran.of_rows_counter rfl rfl

end Belay.Sqlite.Model
