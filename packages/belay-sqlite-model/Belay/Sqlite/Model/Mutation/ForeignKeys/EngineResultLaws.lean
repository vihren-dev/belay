module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
public import Belay.Sqlite.Model.Mutation.ForeignKeys.LookupLaws
public import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Query.Calm.ReferenceLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Each stored image has the property, including the last flushed version of the
focused slot. A single-image state has no companion images to check. -/
def KeyState.ImagesHold (invariant : Database → Prop) (state : KeyState) : Prop :=
  ∀ images, state.images = some images → ∀ slot image, images.get slot = some image → invariant image

/-- The current rows over the focused catalog and all stored images have the property. -/
def KeyState.Holds (invariant : Database → Prop) (catalog : Catalog) (state : KeyState) : Prop :=
  invariant (state.database catalog) ∧ state.ImagesHold invariant

/-- For every invariant, catalog and two states with the same rows and images, the
second state's invariant transfers to the first. Proof sketch: substitute both fields. -/
theorem KeyState.holds_of_rows {invariant : Database → Prop} {catalog : Catalog} {state other : KeyState}
    (rows : state.rows = other.rows) (images : state.images = other.images)
    (holds : other.Holds invariant catalog) : state.Holds invariant catalog := by
  simpa only [Holds, ImagesHold, database, rows, images] using holds

/-- For every catalog, state, position and table: if the database of the state has the table at
the position, the rows of the table are the rows of the state at the position. Proof sketch: the
definition of {name}`Database.table`. -/
theorem KeyState.table_rows {catalog : Catalog} {state : KeyState} {position : Nat} {table : Table}
    (found : (state.database catalog).table position = some table) : table.rows = state.rows.getD position [] := by
  exact Database.table_rows_eq found

/-- For every invariant with {name}`WriteLaws`, catalog, state, position, change of rows and table: if
the state satisfies {name}`KeyState.Holds`, the database of the state has the table at the position, and
the table with the changed rows passes the checks of a write ({name}`LiteralData.constraints` with the
unique keys of the position, and {name}`LiteralData.rowidsDistinct`), and each changed row is a row at the
position or is admitted ({name}`LiteralData.rowAdmitted`), the state after
{name}`KeyState.changeRows` satisfies {name}`KeyState.Holds`. Proof sketch: the database of the changed
state is the database after {name}`Database.setRows`, which is the write of {name}`WriteLaws`. -/
theorem KeyState.holds_write {invariant : Database → Prop} (laws : WriteLaws invariant) {catalog : Catalog}
    {state : KeyState} (holds : state.Holds invariant catalog) {position : Nat} {change : List Row → List Row}
    {table : Table} (found : (state.database catalog).table position = some table)
    (passed : (LiteralData.constraints (catalog.uniqueKeys position table.shape)
        { table with rows := change (state.rows.getD position []) } &&
      LiteralData.rowidsDistinct { table with rows := change (state.rows.getD position []) }) = true)
    (fresh : ∀ row ∈ change (state.rows.getD position []),
      row ∈ state.rows.getD position [] ∨ LiteralData.rowAdmitted table.shape row = true) :
    (state.changeRows position change).Holds invariant catalog := by
  have written := laws.write (state.database catalog) position table (change (state.rows.getD position [])) holds.1 found passed
    fun row member => (fresh row member).imp_left fun held => by rwa [KeyState.table_rows found]
  rw [Database.setRows_eq] at written
  exact ⟨written, holds.2⟩

/-- For every catalog, state, position and table: if the database of the state has the table at
the position, the catalog has the table's entry there. Proof sketch: the definition of
{name}`Database.table`. -/
theorem KeyState.table_shape {catalog : Catalog} {state : KeyState} {position : Nat} {table : Table}
    (found : (state.database catalog).table position = some table) : catalog.tableAt position = some table.shape := by
  exact Database.tableAt_of_table found

/-- For every invariant with {name}`WriteLaws`, catalog, state, position and change of rows that gives a
sublist of each list of rows: if the state satisfies {name}`KeyState.Holds`, the state after
{name}`KeyState.changeRows` satisfies it. A DELETE of a row makes such a change. Proof sketch: the database
of the changed state is the database after {name}`Database.setRows`, which is the sublist law of
{name}`WriteLaws`. -/
theorem KeyState.holds_changeRows_sublist {invariant : Database → Prop} (laws : WriteLaws invariant)
    {catalog : Catalog} {state : KeyState} (holds : state.Holds invariant catalog) {position : Nat}
    {change : List Row → List Row} (sublist : ∀ rows, (change rows).Sublist rows) :
    (state.changeRows position change).Holds invariant catalog := by
  have kept := laws.sublist (state.database catalog) position change holds.1 sublist
  rw [Database.setRows_eq] at kept
  exact ⟨kept, holds.2⟩

/-- For every property of databases and database: if the database has the property, the state
{lit}`{ rows := database.rows }` (the rows of the database, and the default value of each other
field) satisfies {name}`KeyState.Holds` over the catalog of the database. The row engine starts
from this state. Proof sketch: the database of the state is the database. -/
theorem KeyState.holds_start {invariant : Database → Prop} {database : Database}
    (holds : invariant database) : ({ rows := database.rows } : KeyState).Holds invariant database.catalog :=
  ⟨holds, fun _ same => nomatch same⟩

/-- Reconstructing the database of a key state uses the supplied catalog unchanged.
Proof sketch: the reconstruction takes only the rows from the state. -/
theorem KeyState.database_catalog (state : KeyState) (catalog : Catalog) :
    (state.database catalog).catalog = catalog := by rfl

/-! The invariant of the row engine for a property of databases with the laws of {lit}`WriteLaws`
(ADR 0022, D3, slices 2, 3 and 4): the database of each state that the engine reaches has the
property, for a running state and for the state that a FAIL or ROLLBACK stop carries. This module
gives the invariant, its laws over the steps of the {lit}`Except` monad, and the frame facts of a
state. The theorems of the engine take the property as a parameter; "keys unique", the atoms "not
null", "types fit" and "checks hold", "rowids distinct", "rows shaped" and "catalog supported" are
instances. -/

/-- For the given invariant, catalog and stop of the row engine: a stop with the FAIL or ROLLBACK
algorithm carries a state that satisfies {name}`KeyState.Holds`. A stop with an error of
the statement and an undescribed stop require nothing. The error stop carries the state of the
failure for its counts (ADR 0024, D2), but it keeps no rows, so the invariant does not constrain
that state. -/
def KeyStop.Holds (invariant : Database → Prop) (catalog : Catalog) : KeyStop → Prop
  | .stopped _ state => state.Holds invariant catalog
  | .error _ _ | .undescribed => True

/-- For the given properties of values and of stops, and a result: a success has a value with
the first property, and a stop has the second. -/
def ResultHolds {α} (good : α → Prop) (stopGood : KeyStop → Prop) : Except KeyStop α → Prop
  | .ok value => good value
  | .error stop => stopGood stop

/-- For every two properties of values, property of stops, result and continuation: if the
result holds the first property of values and the property of stops, and for each value with
the first property the result of the continuation holds the second property of values and the
property of stops, then their bind holds the second property of values and the property of
stops. Proof sketch: a stop passes through the bind. -/
theorem ResultHolds.bind {α β} {good : α → Prop} {next : β → Prop} {stopGood : KeyStop → Prop}
    {result : Except KeyStop α} {continuation : α → Except KeyStop β} (holds : ResultHolds good stopGood result)
    (step : ∀ value, good value → ResultHolds next stopGood (continuation value)) :
    ResultHolds next stopGood (result >>= continuation) := by
  cases result with
  | error stop => exact holds
  | ok value => exact step value holds

/-- For every two properties of values, property of stops, result and function: if the result
holds the first properties and the function maps each value with the first property to a value
with the second, the mapped result holds the second property and the stop property. Proof
sketch: a stop passes through the map. -/
theorem ResultHolds.map {α β} {good : α → Prop} {next : β → Prop} {stopGood : KeyStop → Prop}
    {result : Except KeyStop α} {function : α → β} (holds : ResultHolds good stopGood result)
    (maps : ∀ value, good value → next (function value)) : ResultHolds next stopGood (function <$> result) := by
  cases result with
  | error stop => exact holds
  | ok value => exact maps value holds

/-- For every property of values, property of stops, step function, list and start value: if the
start value has the property and each step from a value with the property holds both
properties, the fold of the steps over the list ({lit}`List.foldlM`) holds them. Proof sketch:
induction on the list with {name}`ResultHolds.bind`. -/
theorem ResultHolds.foldlM {α β} {good : β → Prop} {stopGood : KeyStop → Prop} {step : β → α → Except KeyStop β}
    (steps : ∀ value element, good value → ResultHolds good stopGood (step value element)) :
    ∀ (list : List α) (start : β), good start → ResultHolds good stopGood (list.foldlM step start)
  | [], start, holds => holds
  | element :: rest, start, holds => by
    rw [List.foldlM_cons]
    exact ResultHolds.bind (steps start element holds) fun value next => ResultHolds.foldlM steps rest value next

/-- For every two properties of values and property of stops: if the first property implies the
second, and the result holds the first, it holds the second. Proof sketch: case analysis on the
result. -/
theorem ResultHolds.mono {α} {good better : α → Prop} {stopGood : KeyStop → Prop} {result : Except KeyStop α}
    (holds : ResultHolds good stopGood result) (implies : ∀ value, good value → better value) :
    ResultHolds better stopGood result := by
  cases result with
  | error stop => exact holds
  | ok value => exact implies value holds

/-- For every two properties of values, two properties of stops and result: if the result holds
the first properties, and each first property implies the second, it holds the second. Proof
sketch: case analysis on the result. -/
theorem ResultHolds.imp {α} {good better : α → Prop} {stopGood stopBetter : KeyStop → Prop} {result : Except KeyStop α}
    (holds : ResultHolds good stopGood result) (implies : ∀ value, good value → better value)
    (stops : ∀ stop, stopGood stop → stopBetter stop) : ResultHolds better stopBetter result := by
  cases result with
  | error stop => exact stops stop holds
  | ok value => exact implies value holds

/-- For every invariant, catalog, start state and result: if the start state satisfies
{name}`KeyState.Holds`, and the result is a state with the rows and images of the start state or an
undescribed stop, the result satisfies the invariant: each success satisfies
{name}`KeyState.Holds` and each stop {name}`KeyStop.Holds`. The foreign-key steps of a
row have such results. Proof sketch: transfer the two stored fields. -/
theorem ResultHolds.holds_of_rows {invariant : Database → Prop} {catalog : Catalog} {start : KeyState}
    (holds : start.Holds invariant catalog) {result : Except KeyStop KeyState}
    (kept : ResultHolds (fun state => state.rows = start.rows ∧ state.images = start.images) (· = .undescribed) result) :
    ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog) result := by
  cases result with
  | error stop => cases kept; trivial
  | ok state => exact KeyState.holds_of_rows kept.1 kept.2 holds

/-- A successful result carries the value invariant.
Proof sketch: reduce the successful branch. -/
theorem ResultHolds.ok_iff {α} (good : α → Prop) (stopGood : KeyStop → Prop) (value : α) :
    ResultHolds good stopGood (.ok value) ↔ good value := by rfl

/-- A failed result carries the stop invariant.
Proof sketch: reduce the error branch. -/
theorem ResultHolds.error_iff {α} (good : α → Prop) (stopGood : KeyStop → Prop) (stop : KeyStop) :
    ResultHolds good stopGood (.error stop) ↔ stopGood stop := by rfl

/-- A stopped write retains the invariant on the reached database and all images.
Proof sketch: the stop contains the reached state. -/
theorem KeyStop.holds_stopped_iff (invariant : Database → Prop) (catalog : Catalog)
    (algorithm : StopAlgorithm) (state : KeyState) :
    KeyStop.Holds invariant catalog (.stopped algorithm state) ↔ invariant (state.database catalog) ∧ state.ImagesHold invariant := by rfl

/-- The state invariant is evaluated on the focused rows and stored images.
Proof sketch: unfold the state predicate. -/
theorem KeyState.holds_iff (invariant : Database → Prop) (catalog : Catalog) (state : KeyState) :
    state.Holds invariant catalog ↔ invariant (state.database catalog) ∧ state.ImagesHold invariant := by rfl

/-- Unmodeled work publishes nothing. Proof sketch: unfold the stop predicate. -/
theorem KeyStop.holds_undescribed (invariant : Database → Prop) (catalog : Catalog) :
    KeyStop.Holds invariant catalog .undescribed := by trivial

/-- A family can start with the supplied rows and a fresh sequence mark.
Proof sketch: pair the local invariant with the supplied image invariant. -/
theorem KeyState.holds_family {invariant : Database → Prop} {db : Database}
    {images : Option (Schemas Database)} (localValid : invariant db)
    (all : ∀ family, images = some family → ∀ slot image, family.get slot = some image → invariant image)
    (mark : Option Int) (slot : SchemaId) :
    ({ rows := db.rows, images, mark, slot } : KeyState).Holds invariant db.catalog :=
  ⟨localValid, all⟩

/-- The companion invariant projects to every stored image.
Proof sketch: specialize to the selected slot. -/
theorem KeyState.ImagesHold.get {invariant : Database → Prop} {state : KeyState}
    (valid : state.ImagesHold invariant) (family : Schemas Database) (same : state.images = some family) :
    ∀ slot image, family.get slot = some image → invariant image :=
  valid family same

/-- For any result satisfying two success/stop contracts, it satisfies both contracts
on its actual branch. Proof sketch: inspect success or error and pair the given facts. -/
theorem ResultHolds.and {α} {a b : α → Prop} {sa sb : KeyStop → Prop} {result : Except KeyStop α}
    (first : ResultHolds a sa result) (second : ResultHolds b sb result) :
    ResultHolds (fun value => a value ∧ b value) (fun stop => sa stop ∧ sb stop) result := by
  cases result <;> exact ⟨first, second⟩

/-- For any result satisfying a success/stop contract, each success also records that
it is the actual result; the stop contract is unchanged. Proof sketch: inspect the result. -/
theorem ResultHolds.with_eq {α} {good : α → Prop} {stopGood : KeyStop → Prop}
    {result : Except KeyStop α} (holds : ResultHolds good stopGood result) :
    ResultHolds (fun value => good value ∧ result = .ok value) stopGood result := by
  cases result <;> first | exact holds | exact ⟨holds, rfl⟩

/-- For any list, if each member's step preserves the success fact or establishes the
stop fact, folding from a good input has that contract. An empty list keeps the input fact.
Proof sketch: induct over the list and compose the actual monadic steps. -/
theorem ResultHolds.foldlM_mem {α β} {good : β → Prop} {stopGood : KeyStop → Prop}
    {step : β → α → Except KeyStop β} (list : List α)
    (steps : ∀ value element, element ∈ list → good value → ResultHolds good stopGood (step value element))
    (start : β) (holds : good start) : ResultHolds good stopGood (list.foldlM step start) := by
  induction list generalizing start with
  | nil => exact holds
  | cons first rest induction =>
    rw [List.foldlM_cons]
    apply ResultHolds.bind (steps start first (by simp) holds)
    intro value reached
    exact induction (fun state item member good => steps state item (by simp [member]) good) value reached

/-- For every row-shaped key state, a successful table lookup is within the row-store
length. Proof sketch: the catalog position is in bounds and row shape equates both lengths. -/
theorem KeyState.table_aligned {catalog : Catalog} {state : KeyState} {position : Nat} {table : Table}
    (shaped : (state.database catalog).RowsShaped) (found : (state.database catalog).table position = some table) :
    position < state.rows.length := by
  have atShape := KeyState.table_shape found
  rw [Catalog.tableAt_eq] at atShape
  cases atObject : catalog[position]? with
  | none => simp [atObject] at atShape
  | some object =>
    have below := List.getElem?_eq_some_iff.mp atObject |>.1
    have aligned : state.rows.length = catalog.length := ((Database.RowsShaped_iff _).mp shaped).1
    omega

/-- For any row found by rowid in a key state, a table exists at that position, contains
the row and gives it the searched rowid. Proof sketch: unpack the successful list lookup. -/
theorem KeyState.foundRow_table {catalog : Catalog} {state : KeyState} {position : Nat} {rowid : Int} {row : Row}
    (found : ((state.database catalog).rowsAt position).find? (·.rowid == rowid) = some row) :
    ∃ table, (state.database catalog).table position = some table ∧ row ∈ table.rows ∧ row.rowid = rowid := by
  have member := List.mem_of_find?_eq_some found
  have same : row.rowid = rowid := beq_iff_eq.mp (List.find?_some (p := fun row : Row => row.rowid == rowid) found)
  cases atTable : (state.database catalog).table position with
  | none => simp [Database.rowsAt_eq, atTable] at member
  | some table =>
    refine ⟨table, rfl, ?_, same⟩
    simpa [Database.rowsAt_eq, atTable] using member

/-! The foreign-key steps of one row keep the rows of the state ({lit}`oldSteps`,
{lit}`newSteps`): they change only the counter of violations, or stop as undescribed. So they
keep the invariant of the row engine for an atom (ADR 0022, D3, slices 2 and 3). -/

/-- For every catalog, state, position, row, links and flag: {name}`oldSteps` gives a state with
the rows and images of the state, or the undescribed stop. Proof sketch: each step of the two folds keeps
the rows (it sets only the counter) or throws {name}`KeyStop.undescribed`. -/
theorem oldSteps_store (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (children parents : List ForeignKeyLink) (ignore : Bool) :
    ResultHolds (fun next => next.rows = state.rows ∧ next.images = state.images) (· = .undescribed)
      (oldSteps catalog state position row children parents ignore) := by
  unfold oldSteps
  refine ResultHolds.bind (good := fun next => next.rows = state.rows ∧ next.images = state.images)
    (ResultHolds.foldlM (fun value link same => ?_) children state ⟨rfl, rfl⟩) fun value same =>
      ResultHolds.foldlM (fun value link same => ?_) parents value same
  all_goals repeat' (first | split | dsimp only)
  all_goals first | exact same | rfl | exact ⟨rfl, rfl⟩

/-- For every catalog, state, position, row, links, flag, old row and changed positions:
{name}`newSteps` gives a state with the rows and images of the state, or the undescribed stop. Proof
sketch: as {name}`oldSteps_store`; the scan is skipped or is a second fold of the same kind. -/
theorem newSteps_store (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (children parents : List ForeignKeyLink) (scan : Bool) (stale : Option Row) (changed : List Nat) :
    ResultHolds (fun next => next.rows = state.rows ∧ next.images = state.images) (· = .undescribed)
      (newSteps catalog state position row children parents scan stale changed) := by
  unfold newSteps
  refine ResultHolds.bind (good := fun next => next.rows = state.rows ∧ next.images = state.images)
    (ResultHolds.foldlM (fun value link same => ?_) children state ⟨rfl, rfl⟩) fun value same => ?_
  · repeat' (first | split | dsimp only)
    all_goals first | exact same | rfl | exact ⟨rfl, rfl⟩
  · split
    · exact same
    · refine ResultHolds.foldlM (fun value link same => ?_) parents value same
      repeat' (first | split | dsimp only)
      all_goals first | exact same | rfl | exact ⟨rfl, rfl⟩

/-- An old-row scan keeps the rows on success and otherwise declines the operation.
Proof sketch: project the rows from {name}`oldSteps_store`. -/
theorem oldSteps_rows (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (children parents : List ForeignKeyLink) (ignore : Bool) :
    ResultHolds (fun next => next.rows = state.rows) (· = .undescribed)
      (oldSteps catalog state position row children parents ignore) :=
  (oldSteps_store catalog state position row children parents ignore).mono fun _ kept => kept.1

/-- A new-row scan keeps the rows on success and otherwise declines the operation.
Proof sketch: project the rows from {name}`newSteps_store`. -/
theorem newSteps_rows (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (children parents : List ForeignKeyLink) (scan : Bool) (stale : Option Row) (changed : List Nat) :
    ResultHolds (fun next => next.rows = state.rows) (· = .undescribed)
      (newSteps catalog state position row children parents scan stale changed) :=
  (newSteps_store catalog state position row children parents scan stale changed).mono fun _ kept => kept.1

/-! The INSERT, UPDATE and DELETE proofs track a bound on foreign key violations.
These laws establish the initial bound and recover valid references at zero. -/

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

/-- A database is admitted by the profile and has unique declared and indexed keys.
Both facts are needed at intermediate row writes. This permits outstanding foreign-key
violations; their bound belongs to {name}`KeyState.CounterBound`. -/
abbrev Database.ForeignKeyReady (profile : Profile) (database : Database) : Prop := database.Admitted profile ∧ database.KeysUnique
/-- For a fixed profile and catalog, a single-image key state is admitted, has unique keys, and its
foreign-key violation count is at most its immediate counter. Intermediate actions can have
a positive counter; only the publication boundary requires row-reference truth. -/
abbrev KeyState.ForeignKeyInvariant (profile : Profile) (catalog : Catalog) (state : KeyState) : Prop :=
  (state.Holds (Database.ForeignKeyReady profile) catalog ∧ state.images = none) ∧ state.CounterBound catalog

/-- A state satisfying the single-image counter invariant is admitted.
Proof sketch: project the focused database fact. -/
theorem KeyState.ForeignKeyInvariant.admitted {profile : Profile} {catalog : Catalog} {state : KeyState}
    (good : KeyState.ForeignKeyInvariant profile catalog state) : (state.database catalog).Admitted profile :=
  good.1.1.1.1

/-- For a fixed profile and catalog, FAIL states satisfy admission, unique keys and
the counter bound; rollback carriers satisfy admission and unique keys only. Raw errors and
undescribed stops impose nothing, because SQL restores an input or snapshot separately. -/
abbrev KeyStop.ForeignKeyInvariant (profile : Profile) (catalog : Catalog) (stop : KeyStop) : Prop :=
  stop.Holds (Database.ForeignKeyReady profile) catalog ∧ stop.CounterBound catalog

/-- For any two key states with identical rows, images and immediate counters, the foreign-key
invariant transfers from the second to the first. Bookkeeping fields can differ.
Proof sketch: transfer the database facts by rows and the bound by rows and counter. -/
theorem KeyState.foreignKeyInvariant_of_rows_counter {profile : Profile} {catalog : Catalog} {state other : KeyState}
    (rows : state.rows = other.rows) (images : state.images = other.images) (counter : state.counter = other.counter) (good : KeyState.ForeignKeyInvariant profile catalog other) :
    KeyState.ForeignKeyInvariant profile catalog state :=
  ⟨⟨KeyState.holds_of_rows rows images good.1.1, images.trans good.1.2⟩, good.2.of_rows_counter rows counter⟩

/-- Schema-level conditions for composing foreign-key checks over future row writes:
child scans agree with parent lookups on stored values, selected column keys are checked for
uniqueness, and any accepted self-parent shortcut implies an ordinary singleton lookup. These quantify all applicable links
and future stored values, so value-changing actions need no initial-row-only assumption.
A catalog with no foreign-key links satisfies every field vacuously. -/
structure Catalog.ForeignKeyComparisons (catalog : Catalog) : Prop where
  /-- Every located catalog link compares all stored child/parent rows consistently in scans and lookups. -/
  scans : ∀ link ∈ catalog.foreignKeyLinks, ∀ position key child parent,
    link.parent = .located position key → catalog.tableAt link.child = some child →
    catalog.tableAt position = some parent → link.LookupScanConsistent child parent key
  /-- Every selected column comparison names a key checked by the actual parent uniqueness checks. -/
  unique : ∀ link ∈ catalog.foreignKeyLinks, ∀ position pairs parent,
    link.parent = .located position (.columns pairs) → catalog.tableAt position = some parent →
    UniqueKey.ofColumns parent.columns (pairs.map Prod.snd) ∈ catalog.uniqueKeys position parent
  /-- Every stored row accepted by a self link's shortcut is found by its ordinary singleton lookup. -/
  self : ∀ link ∈ catalog.foreignKeyLinks, ∀ key shape,
    link.parent = .located link.child key → catalog.tableAt link.child = some shape → link.SelfLookupSound shape key

end Belay.Sqlite.Model
