module

public import Belay.Sqlite.Model.Execution.Dispatch.StreamScan
import all Belay.Sqlite.Model.Execution.Dispatch.StreamScan
public import Belay.Sqlite.Model.Execution.Dispatch.QueryTargetLaws
public import Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaTriggers
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws

public section

set_option doc.verso true

/-! Connect the evaluated SELECT, its observed answer and its retained
successor to the ordinary list of execution attempts so row installation
can commute with the entire SELECT. -/

namespace Belay.Sqlite.Model

/-- For any focused query without a global check, when the requested
clock and counters are available, the scan succeeds and the run is
ready, {name}`SchemaPlan.attempts` returns the singleton list containing
the actual result of {name}`SchemaPlan.finish`, including a possible
failure. The run has no initial database and uses the connection images.
No claim follows for a missing premise. Proof sketch: unfold the ordinary
dispatcher. A query run has no further alternatives. -/
theorem SchemaPlan.attempts_query (p : SchemaPlan) (c : SchemaConnection) (target : Connection)
    (profile : Profile) (clock : Option Clock) (index : Nat) (params : List Value)
    (q : Resolved.Query) (nested : List Resolved.Query) (frame : Database) (value : Int)
    (focus : c.focus p.slot = some target) (localOnly : p.checkAll = false)
    (stmt : p.statement = .query q nested)
    (time : statementClock clock index (.query q nested) = some value)
    (counts : target.state.counters.firstUnknown (Resolved.Statement.query q nested).counterReads = none)
    (scan : scanFrame p.inputs c.state.database target.state.database = .ok frame)
    (ready : (target.state.statementRun value params (.query q nested) none frame
      (some c.state.database)).ready = true) :
    p.attempts c profile clock index params =
      .ok [p.finish profile c target (.query q nested) value index params frame
        (target.state.statementRun value params (.query q nested) none frame (some c.state.database))] := by
  have one : (target.state.statementRun value params (.query q nested) none frame
      (some c.state.database)).alternatives = [] := by rfl
  simp [attempts, focus, program, localOnly, stmt, time, counts, scan, ready, one,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- For every query, nested index, clock and binding list, changing the
target, companion images and scan frame preserves the readiness bit of
{name}`SqlState.statementRun` if counters agree and all resolved reads
agree without initial databases. Both runs use no initial database. Otherwise there is no assertion.
Proof sketch: use the frame substitution law and inspect the query
branch, whose readiness only refers to the source image and counters. -/
theorem SqlState.query_ready (a b : SqlState) (counters : a.counters = b.counters)
    (value : Int) (params : List Value) (q : Resolved.Query) (nested : List Resolved.Query)
    (first second : Database) (images more : Option (Schemas Database))
    (h : ∀ r ∈ q.dependencies nested, r.Agrees first second none none) :
    (a.statementRun value params (.query q nested) none first images).ready =
      (b.statementRun value params (.query q nested) none second more).ready := by
  rw [SqlState.query_frame q nested first second h]
  simp only [SqlState.statementRun, runStatement, counters]

namespace SchemaPlan

/-- Relate the exhaustive projection to the output check in {name}`finish`. -/
private theorem readObservation_eq (p : SchemaPlan) (c : SchemaConnection) (o : Output) :
    p.readObservation c o = if let .unmodeled reason := o then .error reason else .ok (o, p.readSuccessor c) := by
  cases o <;> rfl

/-- For every plan, source and target connection, query, nested index,
profile, position, time, parameters and
frame, assume distinct attachment slots, successful focus and no private edit.
Mapping {name}`finish` to the reply and connection gives {name}`readObservation`
on the ordinary {name}`Output.ofStep`. This includes the same error on
unmodeled output. The run has no initial database and uses the connection
images. The observation substitutes the scan frame for the target database.
There is no assertion if any premise fails.
Proof sketch: use preservation of the focused slot to simplify publication.
A SELECT cannot trigger a private edit or roll back its own transaction. -/
theorem finish_observation (p : SchemaPlan) (profile : Profile)
    (c : SchemaConnection) (target : Connection) (index : Nat) (value : Int)
    (params : List Value) (q : Resolved.Query) (nested : List Resolved.Query) (frame : Database)
    (noEdit : p.privateEdit = none) (focus : c.focus p.slot = some target)
    (valid : c.state.database.ValidSlots) :
    let stmt := Resolved.Statement.query q nested
    let run := target.state.statementRun value params stmt none frame (some c.state.database)
    (p.finish profile c target stmt value index params frame run).map (fun x => (x.output, x.next)) =
      p.readObservation c (Output.ofStep value params stmt {target.state with database := frame}
        run (advanceRun index stmt target.state run)) := by
  have pub := SchemaConnection.publish_query p c target index value params q nested frame focus
    (fun _ found => Schemas.replace_get_self valid found)
  dsimp only at pub
  simp only [finish, pub, noEdit, readObservation_eq]
  split
  · rename_i reason eq
    rw [eq]
    rfl
  · have noRollback : ¬ (c.state.snapshot.isSome = true ∧ c.state.snapshot = none) := by
      cases c.state.snapshot <;> simp
    simp [SchemaConnection.installPrivate, SchemaConnection.rebind,
      Resolved.Statement.changesSchema, Resolved.Statement.commits, noRollback, readSuccessor,
      pure, Except.pure, Except.map]

/-- Project every ordinary attempt to a reply and connection, retaining
outer and per-attempt failures to compare results across installations.
For example, a refused output has no
fabricated successor. -/
def observations (p : SchemaPlan) (c : SchemaConnection) (profile : Profile)
    (clock : Option Clock) (index : Nat) (params : List Value) :=
  (p.attempts c profile clock index params).map fun xs =>
    xs.map fun a => a.map fun x => (x.output, x.next)

/-- For any focused SELECT, nested index, profile, position, bindings,
time and frame, assume the scan and focus succeed, the clock and counters
are available, attachment slots are distinct, and the query run is
ready. Exclude global checks and private edits. Then {name}`observations`
returns a singleton attempt, equal to {name}`readObservation` for the
ordinary query output with the frame as the target database. The run
uses the connection images without an initial database. If any assumption
fails this theorem gives no result.
Proof sketch: apply {name}`attempts_query`, then project the sole attempt
with {name}`finish_observation`. -/
theorem observations_query (p : SchemaPlan) (c : SchemaConnection) (target : Connection)
    (profile : Profile) (clock : Option Clock) (index : Nat) (params : List Value)
    (q : Resolved.Query) (nested : List Resolved.Query) (frame : Database) (value : Int)
    (focus : c.focus p.slot = some target) (localOnly : p.checkAll = false)
    (stmt : p.statement = .query q nested)
    (time : statementClock clock index (.query q nested) = some value)
    (counts : target.state.counters.firstUnknown (Resolved.Statement.query q nested).counterReads = none)
    (scan : scanFrame p.inputs c.state.database target.state.database = .ok frame)
    (ready : (target.state.statementRun value params (.query q nested) none frame
      (some c.state.database)).ready = true)
    (noEdit : p.privateEdit = none) (valid : c.state.database.ValidSlots) :
    let query := Resolved.Statement.query q nested
    let run := target.state.statementRun value params query none frame (some c.state.database)
    p.observations c profile clock index params = .ok [p.readObservation c
      (Output.ofStep value params query {target.state with database := frame}
        run (advanceRun index query target.state run))] := by
  dsimp only [observations]
  rw [p.attempts_query c target profile clock index params q nested frame value
    focus localOnly stmt time counts scan ready]
  exact congrArg (fun x => Except.ok [x])
    (p.finish_observation profile c target index value params q nested frame noEdit focus valid)

open LayoutAssignment

/-- For every query, nested index, installation, connection ID and
successful pair of scans, assume the original target sees identical
{name}`SqlState.statementRun` results on both frames, and
{name}`Output.ofStep` agrees at every fixed run and transition. Both
use no initial image. Require successful original focus, distinct live
attachment slots, known clock and counter inputs, and a ready run with
the original connection images. Exclude global checks and private edits.
For any profile, index and bindings, {name}`observations` after installation
keeps every reply or refusal and maps {name}`onConnection` over the
successors. For example, the frames can differ outside the queried key.
There is no claim if any premise fails.
Proof sketch: first substitute the frame on the original target. Then
transfer readiness and output to the installed target using agreement
of the second frame with itself. Apply {name}`observations_query` twice
and commute the metadata update with installation. -/
theorem observations_install_of_frame (p : SchemaPlan) (f : Lookup) (id : Int)
    (c : SchemaConnection) (target : Connection)
    (profile : Profile) (clock : Option Clock) (index : Nat) (params : List Value)
    (q : Resolved.Query) (nested : List Resolved.Query) (first second : Database) (value : Int)
    (focus : c.focus p.slot = some target) (localOnly : p.checkAll = false)
    (stmt : p.statement = .query q nested)
    (time : statementClock clock index (.query q nested) = some value)
    (counts : target.state.counters.firstUnknown (Resolved.Statement.query q nested).counterReads = none)
    (scan : scanFrame p.inputs c.state.database target.state.database = .ok first)
    (other : scanFrame p.inputs (onConnection f id c).state.database
      (onFocus f id p.slot target).state.database = .ok second)
    (runEq : target.state.statementRun value params (.query q nested) none first (some c.state.database) =
      target.state.statementRun value params (.query q nested) none second (some c.state.database))
    (outEq : ∀ run tr,
      Output.ofStep value params (.query q nested) {target.state with database := first} run tr =
      Output.ofStep value params (.query q nested) {target.state with database := second} run tr)
    (ready : (target.state.statementRun value params (.query q nested) none first
      (some c.state.database)).ready = true)
    (noEdit : p.privateEdit = none) (valid : c.state.database.ValidSlots) :
    p.observations (onConnection f id c) profile clock index params =
      (p.observations c profile clock index params).map (fun xs =>
        xs.map fun x => x.map fun pair => (pair.1, onConnection f id pair.2)) := by
  let t := onFocus f id p.slot target
  have focused : (onConnection f id c).focus p.slot = some t := by
    rw [focus_install, focus]; rfl
  have self : ∀ r ∈ q.dependencies nested, r.Agrees second second none none := by
    intro r _
    cases r <;> rfl
  have same := SqlState.query_ready target.state t.state rfl value params q nested second second
    (some c.state.database) (some (onConnection f id c).state.database) self
  have slots : (onConnection f id c).state.database.ValidSlots :=
    (validSlots_schemas ..).mpr valid
  rw [p.observations_query _ t profile clock index params q nested second value
    focused localOnly stmt time counts other (by rwa [← same, ← runEq]) noEdit slots,
    p.observations_query c target profile clock index params q nested first value
      focus localOnly stmt time counts scan ready noEdit valid]
  dsimp only
  have output := Output.query_targets target.state t.state rfl index value params q nested second second
    (some c.state.database) (some (onConnection f id c).state.database) self
  dsimp only at output
  rw [runEq, outEq, output]
  generalize Output.ofStep .. = out
  cases out <;> simp [readObservation, readSuccessor, onConnection, Except.map]

/-- For every system of replacements, connection ID, query plan, source
and focused target, assume both scans succeed and agree on every query
dependency without initial images. Require distinct attachment slots,
successful original focus, a ready original run on the connection images,
known clock and counter inputs, and no global check or private edit.
For every profile, index and bindings, {name}`observations` after installing
the replacements equals mapping {name}`onConnection` on each original
successor. This retains the reply and any refusal. If a premise fails,
no claim follows.
Proof sketch: dependency agreement gives the two frame equalities by
{name}`SqlState.query_frame` and {name}`Output.query_frame`. Apply
{name}`observations_install_of_frame` to transfer the ordinary attempt. -/
theorem observations_install (p : SchemaPlan) (f : Lookup) (id : Int)
    (c : SchemaConnection) (target : Connection)
    (profile : Profile) (clock : Option Clock) (index : Nat) (params : List Value)
    (q : Resolved.Query) (nested : List Resolved.Query) (first second : Database) (value : Int)
    (focus : c.focus p.slot = some target) (localOnly : p.checkAll = false)
    (stmt : p.statement = .query q nested)
    (time : statementClock clock index (.query q nested) = some value)
    (counts : target.state.counters.firstUnknown (Resolved.Statement.query q nested).counterReads = none)
    (scan : scanFrame p.inputs c.state.database target.state.database = .ok first)
    (other : scanFrame p.inputs (onConnection f id c).state.database
      (onFocus f id p.slot target).state.database = .ok second)
    (dep : ∀ r ∈ q.dependencies nested, r.Agrees first second none none)
    (ready : (target.state.statementRun value params (.query q nested) none first
      (some c.state.database)).ready = true)
    (noEdit : p.privateEdit = none) (valid : c.state.database.ValidSlots) :
    p.observations (onConnection f id c) profile clock index params =
      (p.observations c profile clock index params).map (fun xs =>
        xs.map fun x => x.map fun pair => (pair.1, onConnection f id pair.2)) := by
  exact p.observations_install_of_frame f id c target profile clock index params q nested first
    second value focus localOnly stmt time counts scan other
    (SqlState.query_frame q nested first second dep target.state value params _)
    (Output.query_frame q nested first second dep target.state value params) ready noEdit valid

end SchemaPlan
end Belay.Sqlite.Model
