module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.ResultLaws
public import Belay.Sqlite.Model.Mutation.Triggers.RowCredit
public import Belay.Sqlite.Model.Mutation.ForeignKeys.CounterBoundLaws
import all Belay.Sqlite.Model.Mutation.Triggers.RowCredit
import all Belay.Sqlite.Model.Mutation.ForeignKeys.CounterBoundLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ResultLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.KeyStateLaws

public section

set_option doc.verso true

/-! Trigger programs adjust row credits between nested writes. The foreign key
proofs use these laws to carry the counter bound across those adjustments. -/

namespace Belay.Sqlite.Model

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
