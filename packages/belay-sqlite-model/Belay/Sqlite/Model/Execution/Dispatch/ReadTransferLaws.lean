module

import Belay.Sqlite.Model.Query
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.QueryFrameLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ReadSessionLaws
import all Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy
import all Belay.Sqlite.Model.Execution.Dispatch.SessionPrepare
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.Dispatch.QueryFootprint
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ReadAttemptLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SessionStep

public section

set_option doc.verso true

/-! Lift agreement on physical SELECT reads to ordinary recorded calls. -/

namespace Belay.Sqlite.Model
open LayoutAssignment

/-- Whenever compilation succeeds, preparation affects metadata alone.
Proof sketch: discard busy and failed preparations and inspect the
setting and TEMP flags on the ready branch. -/
private theorem compiled_database {a h : SqliteHandle} {p : PreparedSql}
    {api : PrepareApi} {sql : Syntax.Statement} {ctx : ResolveContext} {peers : List FileAccess}
    (ok : a.compile peers ctx api sql = .ok (.ready h p)) :
    a.session.state.database = h.session.state.database := by
  let start := if sql.opensBeforeLoad then a.openTemp else a
  have original : a.session.state.database = start.session.state.database := by
    unfold start
    split <;> rfl
  unfold SqliteHandle.compile at ok
  dsimp only at ok
  unfold start at original
  generalize (if sql.opensBeforeLoad then a.openTemp else a) = base at original ok
  split at ok
  · cases ok
  cases plan : base.session.prepare ctx sql with
  | error =>
    rw [plan] at ok
    contradiction
  | ok selected =>
    rw [plan] at ok
    simp only [bind, Except.bind] at ok
    split at ok
    · cases ok
    cases ok
    rw [original]
    unfold SqliteHandle.prepared
    split <;> split <;> rfl

/-- For every active direct or prepared program, the original handle
exists and has the same live databases as the selected handle. A failed
lookup gives no claim. For example, recompilation may still update
trigger bindings. Proof sketch: each compilation preserves all live
images, and saving a new statement affects only the statement list. -/
theorem SqliteSystem.active_database {s : SqliteSystem} {id : Int} {key : Option Int}
    {ctx : ResolveContext} {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p)) :
    ∃ a, s.handles.lookup id = some a ∧ a.session.state.database = h.session.state.database := by
  cases lookup : s.handles.lookup id with
  | none => simp [activeProgram, lookup] at active
  | some a =>
    refine ⟨a, rfl, ?_⟩
    cases key with
    | none =>
      cases ok : a.compile (s.locks id a) ctx .v2 sql with
      | error => simp [activeProgram, lookup, ok, Except.toOption] at active
      | ok ready =>
        cases ready <;> simp [activeProgram, lookup, ok, Except.toOption] at active
        obtain ⟨rfl, rfl⟩ := active
        exact compiled_database ok
    | some k =>
      cases saved : a.statements.lookup k with
      | none => simp [activeProgram, lookup, saved] at active
      | some old =>
        cases current : old.current a with
        | true =>
          simp [activeProgram, lookup, saved, current] at active
          rw [active.1]
        | false =>
          cases ok : a.compile (s.locks id a) ctx old.api old.sql with
          | error =>
            cases api : old.api <;> simp [api] at ok <;>
              simp [activeProgram, lookup, saved, current, api, guard, ok, Except.toOption] at active
          | ok ready =>
            cases api : old.api <;> simp [api] at ok <;> cases ready <;>
              simp [activeProgram, lookup, saved, current, api, guard, ok, Except.toOption] at active
            all_goals
              try contradiction
            all_goals
              obtain ⟨rfl, rfl⟩ := active
              have unchanged := compiled_database ok
              exact unchanged

/-- Focusing successfully identifies the live database at the selected slot. -/
private theorem focus_get {c : SchemaConnection} {slot : SchemaId} {target : Connection}
    (focus : c.focus slot = some target) : c.state.database.get slot = some target.state.database := by
  cases current : c.state.database.get slot with
  | none => simp [SchemaConnection.focus, current] at focus
  | some db =>
    cases snap : c.state.snapshot with
    | none => simp [SchemaConnection.focus, current, snap] at focus; subst target; rfl
    | some saved =>
      cases get : saved.get slot <;> simp [SchemaConnection.focus, current, snap, get] at focus
      subst target
      rfl

/-- For every query plan, source system and row installation, suppose
the selected handle retains the live images of the original handle.
Assume successful focus, aligned target rows, a successful original scan,
and a known read-only footprint on which both systems agree. Then the
installed scan succeeds and every query dependency agrees between frames
with no initial image. For example, an empty dependency list needs no
table agreement. An unknown footprint gives no guarantee.
Proof sketch: installation preserves catalogs, so transfer the scan.
Apply {name}`SchemaPlan.queryFootprint_agrees` to the stored handles,
whose live images also supply the active handle. -/
theorem SchemaPlan.installed_dependencies (p : SchemaPlan) (f : Lookup)
    {s : SqliteSystem} {id : Int} {a h : SqliteHandle} {target : Connection}
    {q nested first reads}
    (lookup : s.handles.lookup id = some a)
    (live : a.session.state.database = h.session.state.database)
    (stmt : p.statement = .query q nested)
    (focus : h.session.focus p.slot = some target)
    (aligned : target.state.database.rows.length = target.state.database.catalog.length)
    (scan : scanFrame p.inputs h.session.state.database target.state.database = .ok first)
    (known : p.queryFootprint id h = .known reads [])
    (rows : (Footprint.known reads []).Agrees s (install f s)) :
    ∃ second, scanFrame p.inputs (onConnection f id h.session).state.database
        (onFocus f id p.slot target).state.database = .ok second ∧
      ∀ r ∈ q.dependencies nested, r.Agrees first second none none := by
  let v := database f (.live id p.slot) target.state.database
  have found := focus_get focus
  have loc : ∀ i, p.scanLocation id a i = p.scanLocation id h i := by
    intro i
    simp only [SchemaPlan.scanLocation, live]
  have known' : p.queryFootprint id a = .known reads [] := by
    simpa only [SchemaPlan.queryFootprint, loc] using known
  have installed : (install f s).handles.lookup id = some (onHandle f id a) := by
    rw [lookup_install, lookup]; rfl
  have same : ∀ slot u, a.session.state.database.get slot = some u →
      ∃ w, (onHandle f id a).session.state.database.get slot = some w ∧ u.catalog = w.catalog := by
    intro slot u hit
    exact ⟨database f (.live id slot) u, by simp only [onHandle, onConnection, get_schemas, hit]; rfl, rfl⟩
  have firstAt : a.session.state.database.get p.slot = some target.state.database := live ▸ found
  have nextAt : (onHandle f id a).session.state.database.get p.slot = some v := by
    simp only [onHandle, onConnection, get_schemas, firstAt]
    rfl
  have scan' : scanFrame p.inputs a.session.state.database target.state.database = .ok first := by
    rwa [live]
  obtain ⟨second, other⟩ := scanFrame_transfer same (u := target.state.database) (v := v) rfl scan'
  have len : v.rows.length = v.catalog.length := by simpa [v, database] using aligned
  refine ⟨second, ?_, p.queryFootprint_agrees q nested lookup installed same
    firstAt nextAt aligned len scan' other stmt known' rows⟩
  simpa only [onHandle, onConnection, live, onFocus, v] using other

/-- A known statement clock makes the original clock suitable for
recorded execution on any handle, including one with new rows.
Proof sketch: a clock read requires a supplied function, and a statement
without a clock read bypasses the fallback. -/
private theorem known_clock {p : SchemaPlan} {clock : Option Clock} {index : Nat} {value : Int}
    (known : statementClock clock index p.statement = some value) (h : SqliteHandle) :
    p.recordedClock h clock = clock := by
  cases reads : p.statement.readsClock <;> cases clock <;>
    simp [statementClock, SchemaPlan.recordedClock, reads] at known ⊢

/-- An admitted query with exactly one failed attempt cannot return
a complete recorded result. Proof sketch: the failed bind ends coverage. -/
private theorem SqliteSystem.not_continued {s : SqliteSystem} {id : Int}
    {h : SqliteHandle} {p : PreparedSql} {profile : Profile} {clock : Option Clock}
    {index : Nat} {params : List Value} {q nested reason out t}
    (query : (p.livePlan h).statement = .query q nested)
    (access : journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (.query q nested) = .proceed)
    (time : (p.livePlan h).recordedClock h clock = clock)
    (attempt : (p.livePlan h).attempts h.session profile clock index params = .ok [.error reason])
    (done : s.executePlan id h p profile clock index params true = (.continued out t [], [])) : False := by
  simp [executePlan, query, access, time, attempt] at done
  cases done

/-- A single failed observation comes from a single failed attempt.
Proof sketch: mapping the projection preserves the length and errors. -/
private theorem SchemaPlan.observation_error (p : SchemaPlan) (c : SchemaConnection) (profile : Profile)
    (clock : Option Clock) (index : Nat) (params : List Value) {reason}
    (fail : p.observations c profile clock index params = .ok [.error reason]) :
    p.attempts c profile clock index params = .ok [.error reason] := by
  unfold observations at fail
  cases h : p.attempts c profile clock index params with
  | error => simp [h, Except.map] at fail
  | ok xs =>
    cases xs with
    | nil => simp [h, Except.map] at fail
    | cons a rest =>
      cases a <;> simp [h, Except.map] at fail
      simp [fail]

/-- Any successful read observation uses the read successor. -/
private theorem SchemaPlan.read_success {plan : SchemaPlan} {c : SchemaConnection} {o out next}
    (ok : plan.readObservation c o = .ok (out, next)) : next = plan.readSuccessor c := by
  cases o <;> simp [SchemaPlan.readObservation] at ok <;> exact ok.2.symm

/-- For every active recorded query and installation, suppose the
journal admits the query, focus and scan succeed, the clock and counters
are known, live attachment slots are distinct and the run is ready.
Exclude global checks and private edits. Assume the installed observations
preserve replies and refusals while applying {name}`onConnection` to
successors. Require either no MAIN file, an open transaction, or
unlocked MAIN access without a reservation request. If the original
call gives one complete reply, the installed call gives that same reply
and the installed successor, without alternatives or partial results.
For example, the reply may report an SQL error. A gap or a missing
premise gives no guarantee.
Proof sketch: reduce the original observations to a single ordinary
attempt. A failed attempt contradicts complete execution. Use
{name}`recordedCall_install` for the successful case. -/
theorem SqliteSystem.recordedCall_of_observations (f : Lookup)
    {s : SqliteSystem} {id : Int} {key : Option Int} {ctx : ResolveContext}
    {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value)
    {q nested target first value out t}
    (query : (p.livePlan h).statement = .query q nested)
    (access : journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (.query q nested) = .proceed)
    (focus : h.session.focus (p.livePlan h).slot = some target)
    (localOnly : (p.livePlan h).checkAll = false)
    (time : statementClock clock index (.query q nested) = some value)
    (counts : target.state.counters.firstUnknown (Resolved.Statement.query q nested).counterReads = none)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database target.state.database = .ok first)
    (ready : (target.state.statementRun value params (.query q nested) none first
      (some h.session.state.database)).ready = true)
    (noEdit : (p.livePlan h).privateEdit = none) (valid : h.session.state.database.ValidSlots)
    (same : (p.livePlan h).observations (onConnection f id h.session) ctx.profile clock index params =
      ((p.livePlan h).observations h.session ctx.profile clock index params).map (fun xs =>
        xs.map fun x => x.map fun pair => (pair.1, onConnection f id pair.2)))
    (reader : h.file = none ∨ h.session.state.snapshot.isSome ∨
      h.access = .unlocked ∧ p.wanted.main ≠ .reserved)
    (done : s.recordedCall id key ctx clock index sql params = (.continued out t [], [])) :
    (install f s).recordedCall id key ctx clock index sql params =
      (.continued out (install f t) [], []) := by
  let plan := p.livePlan h
  have times : ∀ k, plan.recordedClock k clock = clock :=
    known_clock (p := plan) (index := index) (value := value) (by unfold plan; rwa [query])
  have one := plan.observations_query h.session target ctx.profile clock index params
    q nested first value focus localOnly query time counts scan ready noEdit valid
  dsimp only at one
  generalize eq : SchemaPlan.readObservation .. = result at one
  cases result with
  | error reason =>
    rw [recordedCall_active active] at done
    exact False.elim (not_continued query access (times _) (SchemaPlan.observation_error _ _ _ _ _ _ one) done)
  | ok pair =>
    rcases pair with ⟨reply, next⟩
    have read := SchemaPlan.read_success eq
    obtain ⟨u, before, after⟩ := recordedCall_install f active clock index params query access
      (times _) (times _) one same (by rw [read]; exact reader)
    rw [done] at before
    cases before
    exact after

/-- For every active query and row installation, assume an admitted
journal action, successful focus with aligned rows, known clock and
counter inputs, successful scan, ready run, distinct live attachment
slots and no private edit. Suppose the plan has a known read-only
footprint, both systems agree on it, and publication is local because
there is no MAIN file, the session has a snapshot, or MAIN is unlocked
without a reservation request. If the ordinary recorded call returns
one complete result, the installed call returns exactly the same reply
and the installed successor, with no alternatives or partial results.
For example, the reply may report an SQL error. A gap or a missing
premise gives no guarantee.
Proof sketch: recover the stored images from the active program. Transfer
the physical scan and its dependencies, then the ordinary observations.
A failed attempt contradicts complete execution. Finally commute local
publication with installation and identify the original result. -/
theorem SqliteSystem.recordedCall_footprint (f : Lookup)
    {s : SqliteSystem} {id : Int} {key : Option Int} {ctx : ResolveContext}
    {sql : Syntax.Statement} {h : SqliteHandle} {p : PreparedSql}
    (active : s.activeProgram id key ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value)
    {q nested target first value reads out t}
    (query : (p.livePlan h).statement = .query q nested)
    (access : journal (s.locks id h) h.access p.wanted.main h.session.state.snapshot.isNone
      (.query q nested) = .proceed)
    (focus : h.session.focus (p.livePlan h).slot = some target)
    (aligned : target.state.database.rows.length = target.state.database.catalog.length)
    (time : statementClock clock index (.query q nested) = some value)
    (counts : target.state.counters.firstUnknown (Resolved.Statement.query q nested).counterReads = none)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database target.state.database = .ok first)
    (ready : (target.state.statementRun value params (.query q nested) none first
      (some h.session.state.database)).ready = true)
    (noEdit : (p.livePlan h).privateEdit = none) (valid : h.session.state.database.ValidSlots)
    (known : (p.livePlan h).queryFootprint id h = .known reads [])
    (rows : (Footprint.known reads []).Agrees s (install f s))
    (reader : h.file = none ∨ h.session.state.snapshot.isSome ∨
      h.access = .unlocked ∧ p.wanted.main ≠ .reserved)
    (done : s.recordedCall id key ctx clock index sql params = (.continued out t [], [])) :
    (install f s).recordedCall id key ctx clock index sql params =
      (.continued out (install f t) [], []) := by
  let plan := p.livePlan h
  have localOnly : plan.checkAll = false := by
    unfold SchemaPlan.queryFootprint at known
    split at known
    · contradiction
    · rename_i off; exact Bool.eq_false_iff.mpr off
  obtain ⟨a, lookup, live⟩ := active_database active
  obtain ⟨second, other, dep⟩ := plan.installed_dependencies f lookup live query focus aligned scan known rows
  have same := plan.observations_install f id h.session target ctx.profile clock index params
    q nested first second value focus localOnly query time counts scan other dep ready noEdit valid
  exact recordedCall_of_observations f active clock index params query access focus localOnly
    time counts scan ready noEdit valid same reader done

end Belay.Sqlite.Model
