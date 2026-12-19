module

import Belay.Sqlite.Model.Query.Calm.ViolationCountLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.Phases
public import Belay.Sqlite.Model.Mutation.ForeignKeys.Phases
public import Belay.Sqlite.Model.Query.Calm.RowReferenceLaws

public section

set_option doc.verso true

/-! The INSERT, UPDATE and DELETE proofs track a bound on foreign key violations.
These laws establish the initial bound and recover valid references at zero. -/

namespace Belay.Sqlite.Model

/-- For the fixed catalog and row-engine state, the number of unsatisfied row/declaration
pairs is at most the immediate FK counter. This constrains all tables together and permits
outstanding violations while actions or triggers run. A negative counter cannot satisfy it. -/
def KeyState.CounterBound (catalog : Catalog) (state : KeyState) : Prop :=
  ((state.database catalog).foreignKeyViolations : Int) ≤ state.counter

/-- For every catalog and state with the counter bound, a zero counter implies that all row
references hold under the catalog-selected mapping. Proof sketch: a nonnegative count below
zero is zero, and {name}`Database.foreignKeyViolations_zero` gives the row fact. -/
theorem KeyState.CounterBound.zero {catalog : Catalog} {state : KeyState}
    (bound : state.CounterBound catalog) (zero : state.counter = 0) :
    (state.database catalog).RowReferencesHold catalog.foreignKeyMapping := by
  apply (Database.foreignKeyViolations_zero (state.database catalog)).mp
  unfold KeyState.CounterBound at bound
  omega

/-- For every database with valid selected row references, its initial row-engine state has
the counter bound. Proof sketch: its violation count and initial counter are both zero. -/
theorem KeyState.CounterBound.start {database : Database}
    (holds : database.RowReferencesHold database.catalog.foreignKeyMapping) :
    ({ rows := database.rows } : KeyState).CounterBound database.catalog := by
  change (database.foreignKeyViolations : Int) ≤ 0
  rw [(database.foreignKeyViolations_zero).mpr holds]
  decide

/-- For every catalog and two states with equal rows and FK counters, the first has the
counter bound when the second does. Other metadata, including statement change counts, is
unrestricted. Proof sketch: the bound reads only these two fields. -/
theorem KeyState.CounterBound.of_rows_counter {catalog : Catalog} {state other : KeyState}
    (rows : state.rows = other.rows) (counter : state.counter = other.counter)
    (bound : other.CounterBound catalog) : state.CounterBound catalog := by
  simpa only [KeyState.CounterBound, KeyState.database, rows, counter] using bound

/-- For a row-engine stop, a FAIL state has the counter bound. Other errors require nothing:
the SQL run discards their state and keeps its input or saved transaction snapshot. The
snapshot's row fact is a separate entry requirement of the run-preservation theorem. -/
def KeyStop.CounterBound (catalog : Catalog) : KeyStop → Prop
  | .stopped .fail state => state.CounterBound catalog
  | .stopped .rollback _ | .error _ _ | .undescribed => True

/-- FAIL retains the counter bound on its reached state.
Proof sketch: reduce the FAIL case of the stop bound. -/
theorem KeyStop.counterBound_fail_iff (catalog : Catalog) (state : KeyState) :
    KeyStop.CounterBound catalog (.stopped .fail state) ↔ state.CounterBound catalog := by rfl

end Belay.Sqlite.Model
