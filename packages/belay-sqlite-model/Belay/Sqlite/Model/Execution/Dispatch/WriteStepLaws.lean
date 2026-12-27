module

public import Belay.Sqlite.Model.Execution.Dispatch.InsertFrameLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.Output

public section

set_option doc.verso true

/-! A failing write can expose a saved image. Track both images through each step. -/

namespace Belay.Sqlite.Model

variable (live saved : Database → Database)

/-- Transform the visible database and, when present, its saved transaction
image independently. For example, a patch can update only the visible rows
by taking the identity for the saved image. Clock and counters stay fixed. -/
@[expose] def SqlState.mapImages (s : SqlState) : SqlState :=
  { s with database := live s.database, snapshot := s.snapshot.map saved }

/-- Apply {name}`SqlState.mapImages` without changing connection settings.
For example, the caller can patch the snapshot alone before a rollback. -/
@[expose] def Connection.mapImages (c : Connection) : Connection :=
  { c with state := c.state.mapImages live saved }

/-- Transform the result of an ordinary statement. Supply whether the input
had a snapshot. A terminal failure in an open transaction restores that
snapshot, whereas a pending failure retains both images. Transaction
control itself requires a different law. -/
@[expose] def SqlTransition.mapImages (hadSnapshot : Bool) : SqlTransition → SqlTransition
  | .next s => .next (s.mapImages live saved)
  | .halt (.success db) => .halt (.success (live db))
  | .halt (.pending original db error) => .halt (.pending (saved original) (live db) error)
  | .halt (.failure pos reason db) =>
    .halt (.failure pos reason (if hadSnapshot then saved db else live db))

/-- For every state, position and effect, publishing after transforming
the input images and reached database transforms the published transition.
Proof sketch: split on success and the presence of a snapshot. On error
{name}`SqlState.failed` selects the snapshot for a transaction rollback,
the reached database for FAIL and the input database for other failures.
Without a transaction even a rollback uses the visible image. -/
theorem SqlState.publish_mapImages (s : SqlState) (position : Nat) (effect : Effect) :
    (s.mapImages live saved).publish position (effect.mapTarget live) =
      (s.publish position effect).mapImages live saved s.snapshot.isSome := by
  cases effect with
  | ok => rfl
  | error pair =>
    obtain ⟨error, reached⟩ := pair
    cases snap : s.snapshot <;>
      simp only [publish, Effect.mapTarget, mapImages, failed, finish, snap, Option.map_some,
        Option.map_none, Option.isSome_none, Option.isSome_some]
    all_goals repeat' first | rfl | split

/-- For every transition, snapshot flag and counts, either order of
applying counts and mapping images gives the same transition. Proof sketch:
only a continuing state updates counters, independently of storage. -/
theorem SqlTransition.counted_mapImages (had : Bool) (tr : SqlTransition) (counts : Counts) :
    (tr.mapImages live saved had).counted counts =
      (tr.counted counts).mapImages live saved had := by
  cases tr with
  | next => rfl
  | halt o => cases o <;> rfl

/-- For every statement except transaction control, position, state and
run, advancing the transformed run transforms the transition. Proof sketch:
each allowed constructor publishes the effect, so {name}`SqlState.publish_mapImages`
applies before commuting the counter update. -/
theorem advanceRun_mapImages (index : Nat) (stmt : Resolved.Statement)
    (ordinary : stmt ≠ .begin ∧ stmt ≠ .commit ∧ stmt ≠ .rollback) (state : SqlState) (run : StatementRun) :
    advanceRun index stmt (state.mapImages live saved) (run.mapTarget live) =
      (advanceRun index stmt state run).mapImages live saved state.snapshot.isSome := by
  have step (s : SqlState) (e : Effect) : advanceWith index stmt s e = s.publish index e := by
    cases stmt <;> first | rfl | simp at ordinary
  simp only [advanceRun, StatementRun.mapTarget, step, SqlState.publish_mapImages,
    SqlTransition.counted_mapImages]

/-- Select the transformation for the database that becomes visible
after an ordinary statement. For example, a terminal failure with a prior
snapshot switches to the saved transformation. -/
@[expose] def SqlTransition.visibleMap (hadSnapshot : Bool) : SqlTransition → Database → Database
  | .halt (.failure ..) => if hadSnapshot then saved else live
  | .next _ | .halt (.success _) | .halt (.pending ..) => live

/-- For every connection, resolution result, counts and transition,
mapping images commutes with forming the successor using the transform
selected by {name}`SqlTransition.visibleMap`. Proof sketch: split terminal
failures by the input snapshot. Each branch retains the same settings and
counter updates, including those applied on failure. -/
theorem Connection.afterStep_mapImages (c : Connection) (after : ResolveState) (counts : Counts)
    (tr : SqlTransition) :
    (c.mapImages live saved).afterStep after counts
      (tr.mapImages live saved c.state.snapshot.isSome) =
    (c.afterStep after counts tr).mapImages (tr.visibleMap live saved c.state.snapshot.isSome) saved := by
  cases tr with
  | next => rfl
  | halt o =>
    cases o with
    | success | pending => rfl
    | failure =>
      cases snap : c.state.snapshot <;>
        simp only [afterStep, afterError, mapImages, SqlTransition.mapImages, SqlTransition.visibleMap,
          SqlState.mapImages, snap, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
          ↓reduceIte, Option.map_none]

/-- For every transition and prior snapshot flag, mapping images
preserves the reported error. Proof sketch: inspect each outcome, whose
error and position fields remain unchanged. -/
theorem SqlTransition.haltError_mapImages (tr : SqlTransition) (had : Bool) :
    haltError (tr.mapImages live saved had) = haltError tr := by
  cases tr with
  | next => rfl
  | halt o => cases o <;> rfl

/-- For every INSERT SELECT and pair of scan states with equal counters
and agreement on each nested query, changing only the run and transition
images preserves the full output. No nested-query premise is needed for
an empty list. Proof sketch: use {name}`Resolved.statementContext_agrees`
for RETURNING and inspect each transition. Written rows and errors agree. -/
theorem Output.ofStep_insertSelect_mapImages (clock : Int) (params : List Value)
    (target : Nat) (cells : List Resolved.SourceCell) (q : Resolved.Query)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subs : List Resolved.Query) (rules : Option Resolved.WriteRules)
    (s t : SqlState) (counts : t.counters = s.counters)
    (nested : ∀ sub ∈ subs, Resolved.Query.Agrees t.database s.database none none sub)
    (run : StatementRun) (tr : SqlTransition) (had : Bool) :
    let stmt := Resolved.Statement.insertSelect target cells q clauses returning algorithm subs rules
    Output.ofStep clock params stmt t (run.mapTarget live) (tr.mapImages live saved had) =
      Output.ofStep clock params stmt s run tr := by
  simp only [Output.ofStep, statementOutput, SqlTransition.haltError_mapImages, counts,
    StatementRun.mapTarget, Resolved.statementContext_agrees clock _ params t.database s.database
      subs none none nested]
  cases tr with
  | next => rfl
  | halt o => cases o <;> rfl

/-- For every non-control statement and run, evolving a transformed
connection gives the transformed successor under the same resolution result.
Proof sketch: combine {name}`advanceRun_mapImages` and
{name}`Connection.afterStep_mapImages`. The run transformation preserves
the counts even on a failed write. -/
theorem Connection.afterStep_advanceRun_mapImages (c : Connection) (after : ResolveState)
    (index : Nat) (stmt : Resolved.Statement) (ordinary : stmt ≠ .begin ∧ stmt ≠ .commit ∧ stmt ≠ .rollback)
    (run : StatementRun) :
    let tr := advanceRun index stmt c.state run
    let changed := c.mapImages live saved
    let mapped := run.mapTarget live
    changed.afterStep after mapped.counts (advanceRun index stmt changed.state mapped) =
      (c.afterStep after run.counts tr).mapImages (tr.visibleMap live saved c.state.snapshot.isSome) saved := by
  dsimp only
  rw [show (c.mapImages live saved).state = c.state.mapImages live saved from rfl,
    advanceRun_mapImages live saved index stmt ordinary]
  exact c.afterStep_mapImages live saved after run.counts _

/-- For every INSERT SELECT and run, if the two scan databases agree
on every nested query then advancing the transformed target state and run
preserves the entire output, including errors. This assumes a corresponding
run, so it does not assert source agreement. Proof sketch: apply
{name}`advanceRun_mapImages` to the target, then
{name}`Output.ofStep_insertSelect_mapImages` to the scan states. -/
theorem Output.ofStep_insertSelect_advanceRun (index : Nat) (clock : Int) (params : List Value)
    (target : Nat) (cells : List Resolved.SourceCell) (q : Resolved.Query)
    (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
    (algorithm : Option ConflictAlgorithm) (subs : List Resolved.Query) (rules : Option Resolved.WriteRules)
    (state : SqlState) (a b : Database)
    (nested : ∀ sub ∈ subs, Resolved.Query.Agrees b a none none sub) (run : StatementRun) :
    let stmt := Resolved.Statement.insertSelect target cells q clauses returning algorithm subs rules
    let changed := state.mapImages live saved
    let mapped := run.mapTarget live
    Output.ofStep clock params stmt { changed with database := b } mapped
        (advanceRun index stmt changed mapped) =
      Output.ofStep clock params stmt { state with database := a } run
        (advanceRun index stmt state run) := by
  dsimp only
  rw [advanceRun_mapImages live saved index _ (by simp)]
  exact Output.ofStep_insertSelect_mapImages live saved clock params target cells q clauses returning
    algorithm subs rules { state with database := a } { state.mapImages live saved with database := b }
    rfl nested run _ _

/-- For every transition from an idle state, the visible database uses
the live transformation even for a terminal failure. Proof sketch: inspect
each outcome with the snapshot flag cleared. -/
theorem SqlTransition.visibleMap_idle (s : SqlState) (idle : s.snapshot = none) (tr : SqlTransition) :
    tr.visibleMap live saved s.snapshot.isSome = live := by
  rw [idle]
  cases tr with
  | next => rfl
  | halt o => cases o <;> rfl

end Belay.Sqlite.Model
