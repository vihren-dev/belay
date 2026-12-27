module

public import Belay.Sqlite.Model.Execution.Dispatch.SessionStep
import all Belay.Sqlite.Model.Execution.Dispatch.SessionStep
import all Belay.Sqlite.Model.Execution.Dispatch.SessionJournal
import all Belay.Sqlite.Model.Execution.Dispatch.SystemStep
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaTriggers
import all Belay.Sqlite.Model.Execution.Dispatch.Coverage
import all Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! A statement can read the supplied clock, but the acting session keeps
its external clock across all covered executions. -/

namespace Belay.Sqlite.Model

/-- Publishing an effect for any target preserves the session clock
whenever the replacement succeeds. -/
private theorem SchemaConnection.publish_clock {c after : SchemaConnection} {p : SchemaPlan}
    {target : Connection} (ok : c.publish p target = some after) :
    after.state.clock = c.state.clock := by
  dsimp only [publish] at ok
  cases eq : c.state.database.replace p.slot target.state.database <;> rw [eq] at ok
  · contradiction
  cases ok
  rfl

/-- Any successful private catalog edit leaves the session clock unchanged. -/
private theorem SchemaConnection.installPrivate_clock {c after : SchemaConnection} {profile : Profile}
    {changed : Option Catalog} (ok : c.installPrivate profile changed = some after) :
    after.state.clock = c.state.clock := by
  dsimp only [installPrivate] at ok
  split at ok
  · cases ok; rfl
  · split at ok
    · split at ok
      · contradiction
      · cases ok; rfl
    · contradiction

/-- Rebinding triggers preserves the clock for every statement, on both
success and failure, including rollback. -/
private theorem SchemaConnection.rebind_clock (c : SchemaConnection) (before : Schemas Database)
    (slot : SchemaId) (bindings : TriggerBindings) (s : Resolved.Statement) (success rollback : Bool) :
    (c.rebind before slot bindings s success rollback).state.clock = c.state.clock := by
  simp only [rebind]
  repeat' first | rfl | split

/-- For every plan, profile, connection, target, resolved statement,
time, index, bindings, frame and alternative, any successful
{name}`SchemaPlan.finish` returns the input session clock in the successor.
A failed finish imposes no condition. Proof sketch: companion images,
publication, private catalog edits and trigger rebinding each preserve
the clock from the session, regardless of the local target clock. -/
theorem SchemaPlan.finish_clock {p : SchemaPlan} {profile : Profile} {c : SchemaConnection}
    {target : Connection} {s : Resolved.Statement} {value : Int} {index : Nat} {params : List Value}
    {frame : Database} {alt : StatementRun} {x : SchemaExecution}
    (ok : p.finish profile c target s value index params frame alt = .ok x) :
    x.next.state.clock = c.state.clock := by
  dsimp only [finish, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · contradiction
  all_goals
    split at ok
    · rename_i published found
      split at ok
      · rename_i edited installed
        cases ok
        rw [SchemaConnection.rebind_clock, SchemaConnection.installPrivate_clock installed,
          SchemaConnection.publish_clock found]
        rfl
      · contradiction
    · contradiction

/-- Each covered success from an incomplete listing uses the same
finishing operation. Proof sketch: extract the successful source order
or materialization effect and apply {name}`SchemaPlan.finish_clock`. -/
private theorem SchemaPlan.incomplete_clock {p : SchemaPlan} {profile : Profile}
    {c : SchemaConnection} {target : Connection} {s : Resolved.Statement} {value : Int}
    {index : Nat} {params : List Value} {frame : Database} {x : SchemaExecution}
    (member : .ok x ∈ incompleteAttemptsWith frame
      (fun stmt alt => p.finish profile c target stmt value index params frame alt.toRun)
      params target s value) : x.next.state.clock = c.state.clock := by
  unfold incompleteAttemptsWith at member
  split at member
  · dsimp only at member
    split at member
    · obtain ⟨prod, _, built⟩ := List.mem_map.mp member
      cases prod with
      | none => contradiction
      | some source =>
        simp only [insertOrderAttempt] at built
        split at built
        · exact finish_clock built
        · contradiction
    · contradiction
  · obtain ⟨_, _, built⟩ := List.mem_map.mp member
    exact finish_clock built
  all_goals contradiction

/-- For every plan, session, profile, optional clock, index and parameter
list, if {name}`SchemaPlan.attempts` returns a list, each successful entry
has a successor with the original session clock. This includes successes
alongside gaps. Errors and empty lists impose no condition.
Proof sketch: discard failures before the run. In a complete listing each
entry comes from {name}`SchemaPlan.finish`. In an incomplete one, each
covered source order or effect still goes through that same operation. -/
theorem SchemaPlan.attempts_clock {p : SchemaPlan} {c : SchemaConnection} {profile : Profile}
    {clock : Option Clock} {index : Nat} {params : List Value}
    {xs : List (Except String SchemaExecution)} (ok : p.attempts c profile clock index params = .ok xs)
    {x : SchemaExecution} (member : .ok x ∈ xs) : x.next.state.clock = c.state.clock := by
  simp only [attempts, bind, Except.bind] at ok
  cases focused : c.focus p.slot with
  | none => rw [focused] at ok; cases ok
  | some target =>
    rw [focused] at ok
    cases selected : p.program c.state.database with
    | error => simp [selected] at ok
    | ok s =>
      simp only [selected] at ok
      split at ok
      case h_2 => cases ok
      split at ok
      · cases ok
      split at ok
      · cases ok
      split at ok
      · cases ok
        rcases List.mem_cons.mp member with impossible | covered
        · contradiction
        · exact incomplete_clock covered
      cases ok
      obtain ⟨_, _, built⟩ := List.mem_map.mp member
      exact finish_clock built

namespace SqliteSystem

/-- Busy handling keeps the actor's clock even when it restores the prior
database and updates the statement counters. -/
private theorem busy_clock (s : SqliteSystem) (id : Int) (h : SqliteHandle) (write : Bool)
    (attempt : Connection) :
    ((s.busyState id h write attempt).handles.lookup id).map (fun a => a.session.state.clock) =
      some h.session.state.clock := by
  simp only [busyState, update]
  split <;> simp [List.lookup, SqliteHandle.withAccess, SqliteHandle.withMain, SqliteHandle.current]

/-- Every publication keeps the acting handle at the front of the handle
list with the clock from its own schema execution. -/
private theorem publish_clock (s : SqliteSystem) (id : Int) (h : SqliteHandle) (plan : SchemaPlan)
    (wanted : Requests) (x : SchemaExecution) :
    ((s.publishSession id h plan wanted x).handles.lookup id).map (fun a => a.session.state.clock) =
      some x.next.state.clock := by
  have kept : (h.completed plan wanted x).session.state.clock = x.next.state.clock := by
    simp only [SqliteHandle.completed]
    repeat' first | rfl | split
  simp only [publishSession]
  split
  · split <;> simp [putHandle, List.lookup, kept]
  · simp [putHandle, kept]

/-- Successful sequencing preserves every entry in order. -/
private theorem sequenced {A : Type} {xs : List (Except String A)} {ys : List A}
    (ok : xs.mapM _root_.id = .ok ys) : xs = ys.map Except.ok := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases x with
    | error => contradiction
    | ok x =>
      cases rest : xs.mapM _root_.id <;> rw [rest] at ok
      · contradiction
      cases ok
      simp [ih rest]

/-- Projecting the attempts to a complete list, or keeping their successes
alongside a gap, can only return executions from successful entries.
If finishing each such entry preserves the given actor clock, every
returned execution preserves it too. Empty lists require nothing.
Proof sketch: extract a successful entry from the filtered list on
failure or from the original list after successful sequencing. -/
private theorem project_clock (attempts : Except String (List (Except String SchemaExecution)))
    (finish : SchemaExecution → SystemExecution) (id : Int) (clock : Clock)
    (law : ∀ xs, attempts = .ok xs → ∀ x, .ok x ∈ xs →
      ((finish x).next.handles.lookup id).map (fun a => a.session.state.clock) = some clock)
    (exec : SystemExecution)
    (member :
      let results : SystemStep × List SystemExecution := match attempts.bind (·.mapM _root_.id) with
      | .error reason =>
        let covered := (attempts.toOption.getD []).filterMap fun attempt => attempt.toOption.map finish
        (.ended reason, covered)
      | .ok [] => (.ended unmodeledHere, [])
      | .ok (x :: xs) => (.continued (finish x).output (finish x).next (xs.map finish), [])
      exec ∈ results.1.executions ++ results.2) :
    (exec.next.handles.lookup id).map (fun a => a.session.state.clock) = some clock := by
  cases attempts with
  | error => contradiction
  | ok xs =>
    simp only [Except.bind] at member
    cases listed : xs.mapM _root_.id with
    | error =>
      rw [listed] at member
      obtain ⟨entry, found, result⟩ := List.mem_filterMap.mp member
      cases entry with
      | error => contradiction
      | ok x =>
        cases result
        exact law xs rfl x found
    | ok ys =>
      rw [listed] at member
      cases ys with
      | nil => contradiction
      | cons x rest =>
        simp only [SystemStep.executions, List.append_nil] at member
        obtain ⟨y, found, rfl⟩ := List.mem_map.mp (show exec ∈ (x :: rest).map finish from member)
        exact law xs rfl y (by rw [sequenced listed]; exact List.mem_map_of_mem found)

/-- For every system, actor identifier, supplied handle, program,
profile, optional clock, index, bindings and recording flag, take any
execution in the result of {name}`executePlan`. This includes the primary
and all other {name}`SystemStep.executions` on continuation, and every
retained alternative when execution ends with a gap. In each successor
the actor identifier resolves to a handle whose entire clock function
equals that of the supplied handle. No prior handle lookup is required.
An empty result imposes no condition and other handles are unconstrained.
Proof sketch: busy and blocked outcomes retain the actor clock through
counter updates. On ordinary publication, extract the successful schema
attempt and use {name}`SchemaPlan.attempts_clock`. The updated handle
precedes any notified peers. -/
theorem executePlan_clock (s : SqliteSystem) (id : Int) (h : SqliteHandle) (p : PreparedSql)
    (profile : Profile) (clock : Option Clock) (index : Nat) (params : List Value)
    (recorded : Bool) (x : SystemExecution)
    (member :
      let results := s.executePlan id h p profile clock index params recorded
      x ∈ results.1.executions ++ results.2) :
    (x.next.handles.lookup id).map (fun a => a.session.state.clock) = some h.session.state.clock := by
  dsimp only [executePlan, Id.run, pure] at member
  generalize journal _ _ _ _ _ = action at member
  let plan := p.livePlan h
  let wanted := if !h.session.state.snapshot.isNone && (plan.statement matches .begin)
    then Requests.empty else p.wanted
  let supplied := if recorded then plan.recordedClock h clock else clock
  let attempts := plan.attempts h.session profile supplied index params
  let write := plan.statement.kind matches .write
  cases action with
  | busy =>
    simp [busy, SystemStep.executions] at member
    subst x
    exact busy_clock s id h write h.current
  | pending =>
    simp [busy, SystemStep.executions] at member
    subst x
    exact busy_clock s id (h.withAccess .pending) false (h.withAccess .pending).current
  | proceed =>
    refine project_clock attempts (fun a => ⟨a.output, s.publishSession id h plan wanted a⟩)
      id _ ?_ x member
    intro xs ok a listed
    exact (publish_clock s id h plan wanted a).trans (congrArg some (SchemaPlan.attempts_clock ok listed))
  | blockedCommit =>
    refine project_clock attempts (s.blockedExecution id h write) id _ ?_ x member
    intro xs ok a listed
    simp only [blockedExecution, busy_clock]

end SqliteSystem
end Belay.Sqlite.Model
