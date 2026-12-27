module

public import Belay.Sqlite.Model.Execution.Dispatch.InsertFrameLaws
public import Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.FocusLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep

public section

set_option doc.verso true

/-! Ordinary INSERT SELECT attempts use the original list of alternatives,
including failed alternatives. Transform the target before publication. -/

namespace Belay.Sqlite.Model.SchemaPlan
open LayoutAssignment

/-- A ready local statement finishes each ordinary alternative, in order.
Proof sketch: the focus, inputs and scan determine the run and its
readiness excludes partial enumeration. -/
private theorem ready_attempts (p : SchemaPlan) (c : SchemaConnection) (target : Connection)
    (profile : Profile) (clock : Option Clock) (index : Nat) (params : List Value)
    (stmt : Resolved.Statement) (frame : Database) (value : Int)
    (focus : c.focus p.slot = some target) (localOnly : p.checkAll = false)
    (shape : p.statement = stmt)
    (time : statementClock clock index stmt = some value)
    (counts : target.state.counters.firstUnknown stmt.counterReads = none)
    (scan : scanFrame p.inputs c.state.database target.state.database = .ok frame)
    (ready : (target.state.statementRun value params stmt none frame
      (some c.state.database)).ready = true) :
    let run := target.state.statementRun value params stmt none frame (some c.state.database)
    p.attempts c profile clock index params =
      .ok ((run :: run.alternatives.map StatementRun.Alternative.toRun).map
        (p.finish profile c target stmt value index params frame)) := by
  simp [attempts, focus, program, localOnly, shape, time, counts, scan, ready,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- For every lookup, ID, schema connection, focused connection, profile,
clock, index, bindings and local INSERT SELECT plan without rules,
assume successful focus, known time and counters and a ready ordinary
run on the first scan. Assume the lookup leaves the target untouched
and the second scan succeeds with the same catalog and the frames satisfy
{name}`Resolved.Query.InsertReads`. Then {name}`attempts` finishes the original list in order
on the first connection. On the transformed connection it is
exactly {name}`finish` on the transformed target and second frame for
each original run after {name}`StatementRun.mapTarget`, in order.
Failures are retained. The theorem makes no claim on incomplete runs,
unavailable inputs or any other failed premise.

Proof sketch: focus commutes with installation. Transfer the ordinary
run and apply readiness to the new attempts. Mapping all alternatives
commutes with converting them to individual runs. -/
theorem attempts_insertSelect (p : SchemaPlan) (f : Lookup) (id : Int)
    (c : SchemaConnection) (target : Connection) (profile : Profile)
    (clock : Option Clock) (index : Nat) (params : List Value)
    {pos cells q clauses returning algorithm subs first second value}
    (focus : c.focus p.slot = some target) (localOnly : p.checkAll = false)
    (shape : p.statement = .insertSelect pos cells q clauses returning algorithm subs none)
    (miss : ∀ obj, target.state.database.catalog[pos]? = some obj →
      f (.live id p.slot) obj.name = none)
    (time : statementClock clock index p.statement = some value)
    (counts : target.state.counters.firstUnknown p.statement.counterReads = none)
    (scan : scanFrame p.inputs c.state.database target.state.database = .ok first)
    (other : scanFrame p.inputs (onConnection f id c).state.database
      (onFocus f id p.slot target).state.database = .ok second)
    (source : second.catalog = first.catalog)
    (reads : q.InsertReads subs params second first)
    (ready : (target.state.statementRun value params p.statement none first
      (some c.state.database)).ready = true) :
    let run := target.state.statementRun value params p.statement none first (some c.state.database)
    let change := database f (.live id p.slot)
    p.attempts c profile clock index params =
      .ok ((run :: run.alternatives.map StatementRun.Alternative.toRun).map
        (p.finish profile c target p.statement value index params first)) ∧
    p.attempts (onConnection f id c) profile clock index params =
      .ok ((run :: run.alternatives.map StatementRun.Alternative.toRun).map fun alt =>
        p.finish profile (onConnection f id c) (onFocus f id p.slot target) p.statement
          value index params second (alt.mapTarget change)) := by
  refine ⟨ready_attempts p c target profile clock index params p.statement first value
    focus localOnly rfl time counts scan ready, ?_⟩
  let t := onFocus f id p.slot target
  have focused : (onConnection f id c).focus p.slot = some t := by
    rw [focus_install, focus]; rfl
  have same := SqlState.statementRun_insertSelect_install f (.live id p.slot)
    target.state t.state pos miss rfl rfl value params cells q clauses returning algorithm
    subs first second source reads (some c.state.database) (some (onConnection f id c).state.database)
  dsimp only at same
  rw [← shape] at same
  have known : (t.state.statementRun value params p.statement none second
      (some (onConnection f id c).state.database)).ready = true := by
    rw [same]; exact ready
  rw [ready_attempts p _ t profile clock index params p.statement second value focused
    localOnly rfl time counts other known, same, StatementRun.mapTarget_runs, List.map_map]
  rfl

end Belay.Sqlite.Model.SchemaPlan
