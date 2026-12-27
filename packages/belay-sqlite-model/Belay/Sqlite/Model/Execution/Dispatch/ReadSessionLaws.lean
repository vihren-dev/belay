module

public import Belay.Sqlite.Model.Execution.Dispatch.ReadAttemptLaws
public import Belay.Sqlite.Model.Execution.Dispatch.PrepareLayoutLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ActiveProgramLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SessionStep
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ReadAttemptLaws

public section

set_option doc.verso true

/-! Lift a single query observation through journal admission and local
publication. The successful attempt can report a SQL error. -/

namespace Belay.Sqlite.Model

/-- For any plan, connection, profile, clock, index and parameters,
if {name}`SchemaPlan.observations` returns a single successful pair,
there exists an actual execution with that output and successor and
{name}`SchemaPlan.attempts` returns exactly that execution. There is
no claim for multiple attempts or a gap.
Proof sketch: inspect the outer result, the list and the single entry. -/
theorem SchemaPlan.observation_success (p : SchemaPlan) (c : SchemaConnection) (profile : Profile)
    (clock : Option Clock) (index : Nat) (params : List Value) (out : Output) (next : SchemaConnection)
    (ok : p.observations c profile clock index params = .ok [.ok (out, next)]) :
    ∃ x, p.attempts c profile clock index params = .ok [.ok x] ∧ x.output = out ∧ x.next = next := by
  unfold observations at ok
  cases h : p.attempts c profile clock index params with
  | error => simp [h, Except.map] at ok
  | ok xs =>
    cases xs with
    | nil => simp [h, Except.map] at ok
    | cons a rest =>
      cases a with
      | error => simp [h, Except.map] at ok
      | ok x =>
        simp [h, Except.map] at ok
        exact ⟨x, by simp [ok]⟩

namespace SqliteSystem

/-- For any system, ID, handle, program, profile, clock, index and bindings,
suppose the live program is a query, the journal admits it, and recorded
clock handling returns the original clock. If the ordinary plan yields
exactly one successful attempt, {name}`executePlan` in recorded mode
returns its output and published state with no alternatives or partial
results. Other journal actions have no obligation.
Proof sketch: simplify journal acquisition and bind the sole attempt. -/
theorem executePlan_query (s : SqliteSystem) (id : Int) (h : SqliteHandle) (p : PreparedSql)
    (profile : Profile) (clock : Option Clock) (index : Nat) (params : List Value)
    {q nested} (query : (p.livePlan h).statement = .query q nested)
    (access : journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (.query q nested) = .proceed)
    (supplied : (p.livePlan h).recordedClock h clock = clock)
    {x : SchemaExecution}
    (attempt : (p.livePlan h).attempts h.session profile clock index params = .ok [.ok x]) :
    s.executePlan id h p profile clock index params true =
      (.continued x.output (s.publishSession id h (p.livePlan h) p.wanted x) [], []) := by
  simp [executePlan, query, access, supplied, attempt]
  rfl

open LayoutAssignment

/-- For every system, ID, key option, context and syntax selecting a handle
and program through {name}`activeProgram`, {name}`recordedCall` is exactly
{name}`executePlan` on that handle and program with the same clock, index
and parameters, using the context's profile with recorded mode set to
true. A missing program gives no conclusion.
Proof sketch: specialize the preparation laws to each kind of call. -/
theorem recordedCall_active {s : SqliteSystem} {id : Int} {key : Option Int}
    {ctx : ResolveContext} {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value) :
    s.recordedCall id key ctx clock index sql params =
      s.executePlan id h p ctx.profile clock index params true := by
  cases key with
  | none => exact sessionCoverage_active active clock index params true
  | some k => exact preparedCoverage_active active clock index params true

/-- Consider any recorded direct or prepared call with a selected query
and an admitted journal action. Require the recorded clock unchanged on
both handles, a single successful observation on the first connection
and equality of all observations after mapping their successors by
{name}`onConnection`. Suppose publication is local because the file is
absent, the successor has a snapshot, or MAIN is unlocked without a
reservation request. Then for every such installation there is a system
successor producing the observed reply, and the transformed call produces
the same reply paired with precisely that successor after {name}`install`.
Both have no alternative executions or partial results. The reply may
report a SQL error. Outside these premises there is no assertion.
Proof sketch: preparation preserves the program and installation preserves
the locks. Recover both single executions, then commute publication with
installation using their corresponding successor connections. -/
theorem recordedCall_install (f : Lookup) {s : SqliteSystem} {id : Int} {key : Option Int}
    {ctx : ResolveContext} {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value)
    {q nested} (query : (p.livePlan h).statement = .query q nested)
    (access : journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (.query q nested) = .proceed)
    (time : (p.livePlan h).recordedClock h clock = clock)
    (otherTime : (p.livePlan h).recordedClock (onHandle f id h) clock = clock)
    {out : Output} {next : SchemaConnection}
    (ok : (p.livePlan h).observations h.session ctx.profile clock index params =
      .ok [.ok (out, next)])
    (same : (p.livePlan h).observations (onConnection f id h.session) ctx.profile clock index params =
      ((p.livePlan h).observations h.session ctx.profile clock index params).map (fun xs =>
        xs.map fun x => x.map fun pair => (pair.1, onConnection f id pair.2)))
    (reader : h.file = none ∨ next.state.snapshot.isSome ∨
      h.access = .unlocked ∧ p.wanted.main ≠ .reserved) :
    ∃ t, s.recordedCall id key ctx clock index sql params = (.continued out t [], []) ∧
      (install f s).recordedCall id key ctx clock index sql params =
        (.continued out (install f t) [], []) := by
  have act := active_installed f id ctx sql active
  have plan := livePlan_onHandle f id h p (catalogs_schemas ..)
  have access' : journal ((install f s).locks id (onHandle f id h)) (onHandle f id h).access
      p.wanted.main (onHandle f id h).session.state.snapshot.isNone (.query q nested) = .proceed := by
    rw [locks_install]
    simpa only [onHandle, onConnection, Option.isNone_map, SqliteHandle.access] using access
  rw [ok] at same
  obtain ⟨x, ex, xo, xn⟩ := SchemaPlan.observation_success _ _ _ _ _ _ _ _ ok
  have ok' : (p.livePlan (onHandle f id h)).observations (onHandle f id h).session
      ctx.profile clock index params = .ok [.ok (out, onConnection f id next)] := by
    rw [plan]
    exact same
  obtain ⟨y, ey, yo, yn⟩ := SchemaPlan.observation_success _ _ _ _ _ _ _ _ ok'
  rw [recordedCall_active active, recordedCall_active act,
    executePlan_query _ _ _ _ _ _ _ _ query access time ex,
    executePlan_query _ _ _ _ _ _ _ _ (by rw [plan]; exact query) access' (by rw [plan]; exact otherTime) ey]
  refine ⟨s.publishSession id h (p.livePlan h) p.wanted x, by rw [xo], ?_⟩
  rw [plan, yo, install_publishSession_query f s id h _ _ x y query (by rwa [xn]) (by rw [xn, yn])]

end SqliteSystem
end Belay.Sqlite.Model
