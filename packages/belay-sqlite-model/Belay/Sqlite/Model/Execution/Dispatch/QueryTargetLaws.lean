module

public import Belay.Sqlite.Model.Execution.Dispatch.QueryFrameLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import Belay.Sqlite.Model.Values
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaTriggers
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! A query leaves its target state intact even if a different scan
frame supplies the data or an expression fails mid-query. -/

namespace Belay.Sqlite.Model

/-- For every optional query run and nested answer,
{name}`dispatchedEffect` returns the input database with success,
overflow, a function error or a type mismatch. The same case holds for every database.
Proof sketch: inspect the nested decision, then the ordinary run. -/
theorem dispatchedEffect_cases (ran : Option (Resolved.SourceRows × Resolved.QueryRun))
    (answer : Option Resolved.NestedAnswer) :
    (∀ d, dispatchedEffect d ran answer = .ok d) ∨
    (∀ d, dispatchedEffect d ran answer = .error (.integerOverflow, d)) ∨
    (∀ d, dispatchedEffect d ran answer = .error (.functionError, d)) ∨
    (∀ d, dispatchedEffect d ran answer = .error (.datatypeMismatch, d)) := by
  cases answer with
  | some a => cases a <;> simp [dispatchedEffect]
  | none =>
    simp only [dispatchedEffect, queryEffect]
    split <;> repeat' first | split | simp

/-- For any connection, resolution state, position, parameters, clock,
query, nested block index, scan frame and optional images,
{name}`Connection.afterStep` on the actual {name}`SqlState.statementRun`
retains the entire target state. The run uses no initial image. Both settings come from the supplied
resolution state. This includes failed and unsupported runs.
Proof sketch: each possible effect preserves the database. On error
an open transaction returns both its original and visible images. The
default counts preserve all counters in both cases. -/
theorem Connection.after_query (c : Connection) (after : ResolveState) (position : Nat)
    (value : Int) (params : List Value) (q : Resolved.Query) (nested : List Resolved.Query)
    (frame : Database) (images : Option (Schemas Database)) :
    let stmt := Resolved.Statement.query q nested
    let run := c.state.statementRun value params stmt none frame images
    c.afterStep after run.counts (advanceRun position stmt c.state run) =
      { c with foreignKeys := after.foreignKeys, recursiveTriggers := after.recursiveTriggers } := by
  simp only [SqlState.statementRun, runStatement, advanceRun, advanceWith]
  generalize q.runOn .. = ran
  generalize q.nestedAnswer .. = answer
  rcases dispatchedEffect_cases ran answer with h | h | h | h <;>
    cases snap : c.state.snapshot <;>
    simp [h, SqlState.publish, SqlTransition.counted, SqlState.failed, SqlState.finish,
      snap, Connection.afterStep, Connection.afterError] <;> rw [← snap]


/-- For any two target states with the same counters and any two scan
frames agreeing on the dependencies of a query and its nested blocks,
the {name}`Output.ofStep` from the actual query runs is identical for
any fixed position, clock and bindings. The companion schemas can vary.
The runs and dependency comparisons use no initial images.
There is no conclusion without agreement.
Proof sketch: substitute one scan frame, then compare the four possible
effects. Successful reads use the same permitted results. A failed
read reports the same error with and without a transaction. -/
theorem Output.query_targets (a b : SqlState) (counters : a.counters = b.counters)
    (position : Nat) (value : Int) (params : List Value) (q : Resolved.Query) (nested : List Resolved.Query)
    (first second : Database) (images more : Option (Schemas Database))
    (h : ∀ r ∈ q.dependencies nested, r.Agrees first second none none) :
    let stmt := Resolved.Statement.query q nested
    let read := fun (s : SqlState) frame db =>
      let run := s.statementRun value params stmt none frame db
      Output.ofStep value params stmt { s with database := frame } run (advanceRun position stmt s run)
    read a first images = read b second more := by
  dsimp only
  rw [SqlState.query_frame q nested first second h, Output.query_frame q nested first second h]
  simp only [SqlState.statementRun, runStatement, advanceRun, advanceWith, counters]
  generalize q.runOn .. = ran
  generalize q.nestedAnswer .. = answer
  rcases dispatchedEffect_cases ran answer with effect | effect | effect | effect <;>
    cases sa : a.snapshot <;> cases sb : b.snapshot <;>
    simp [effect, SqlState.publish, SqlTransition.counted, SqlState.failed, SqlState.finish,
      sa, sb, Output.ofStep, haltError, possibleOutput, counters]

/-- For every plan, connection, target, query, nested blocks, position,
time, parameters and scan frame, if {name}`SchemaConnection.focus` returns
the target and replacing the slot by its own value preserves the images,
{name}`SchemaConnection.publish` after the query restores the connection
with the two resolved settings. The run has no initial image and uses
the connection databases for its companion images. Failed focus has no obligation.
Proof sketch: {name}`Connection.after_query` leaves the state intact.
Split on the saved image, then invert the two successful lookups. -/
theorem SchemaConnection.publish_query (p : SchemaPlan) (c : SchemaConnection) (target : Connection)
    (position : Nat) (value : Int) (params : List Value) (q : Resolved.Query)
    (nested : List Resolved.Query) (frame : Database)
    (focus : c.focus p.slot = some target)
    (restore : ∀ db, c.state.database.get p.slot = some db →
      c.state.database.replace p.slot db = some c.state.database) :
    let stmt := Resolved.Statement.query q nested
    let run := target.state.statementRun value params stmt none frame (some c.state.database)
    (c.companions run).publish p (target.afterStep p.after run.counts
      (advanceRun position stmt target.state run)) =
      some { c with foreignKeys := p.after.foreignKeys, recursiveTriggers := p.after.recursiveTriggers } := by
  dsimp only
  rw [Connection.after_query]
  have noImages : (target.state.statementRun value params (.query q nested) none frame
      (some c.state.database)).images = none := by rfl
  simp only [companions, noImages, Option.getD_none]
  cases found : c.state.database.get p.slot with
  | none => simp [SchemaConnection.focus, found] at focus
  | some db =>
    have same := restore db found
    cases snap : c.state.snapshot with
    | none =>
      simp [SchemaConnection.focus, found, snap] at focus
      subst target
      simp [publish, same] <;> rw [← snap]
    | some saved =>
      cases prev : saved.get p.slot with
      | none => simp [SchemaConnection.focus, found, snap, prev] at focus
      | some old =>
        simp [SchemaConnection.focus, found, snap, prev] at focus
        subst target
        simp [publish, same] <;> rw [← snap]

/-- For every query, nested index, profile, position, clock, parameters
and frame, suppose a plan without a private schema edit focuses a target
whose slot can be put back unchanged. For every successful
{name}`SchemaPlan.finish` on that query's own run, the successor retains
the input images, snapshot, clock and counters. The run has no initial
image and uses the connection databases for its companion images.
The successor uses the two settings
and trigger bindings of the plan and keeps the schema change flag only
inside a transaction. A refused alternative supplies no successor.
Proof sketch: use {name}`SchemaConnection.publish_query`, remove the
empty edit, and simplify the rebind operation for both success and error. -/
theorem SchemaPlan.finished_query (p : SchemaPlan) (profile : Profile)
    (c : SchemaConnection) (target : Connection) (position : Nat) (value : Int)
    (params : List Value) (q : Resolved.Query) (nested : List Resolved.Query)
    (frame : Database) (x : SchemaExecution) (noEdit : p.privateEdit = none)
    (focus : c.focus p.slot = some target)
    (restore : ∀ db, c.state.database.get p.slot = some db →
      c.state.database.replace p.slot db = some c.state.database)
    (done : p.finish profile c target (.query q nested) value position params frame
      (target.state.statementRun value params (.query q nested) none frame (some c.state.database)) = .ok x) :
    x.next = { c with
      state := { c.state with
        schemaChanged := c.state.snapshot.isSome && c.state.schemaChanged
        triggers := some p.bindings }
      foreignKeys := p.after.foreignKeys
      recursiveTriggers := p.after.recursiveTriggers } := by
  have pub := SchemaConnection.publish_query p c target position value params q nested frame focus restore
  dsimp only at pub
  simp only [finish, pub, noEdit] at done
  split at done
  · contradiction
  · simp [SchemaConnection.installPrivate, SchemaConnection.rebind,
      Resolved.Statement.changesSchema, Resolved.Statement.commits] at done
    cases snap : c.state.snapshot <;> simp [snap, pure, Except.pure] at done <;> subst x <;> simp

end Belay.Sqlite.Model
