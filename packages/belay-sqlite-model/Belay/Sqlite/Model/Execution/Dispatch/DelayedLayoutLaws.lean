module

import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.Dispatch.DelayTransferLaws
public import Belay.Sqlite.Model.Execution.Dispatch.MaterializeRunLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SessionJournal
import all Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy
import all Belay.Sqlite.Model.Execution.Dispatch.Materialize
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaStep
import all Belay.Sqlite.Model.Execution.State.SqlState

public import Belay.Sqlite.Model.Execution.Dispatch.DelayTransferLaws
public import Belay.Sqlite.Model.Execution.Dispatch.MirrorCopyLaws
import all Belay.Sqlite.Model.Execution.Dispatch.InstallLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowComponents
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaTriggers
public section

set_option doc.verso true

/-! The selected CTAS execution and its exact group of local effects. -/

namespace Belay.Sqlite.Model

variable {s : SqliteSystem} {id : Int} {h : SqliteHandle} {p : PreparedSql}
    {profile : Profile} {clock : Option Clock} {index : Nat} {params : List Value}
    {answer : SystemExecution} {g : RowGroup}
    {target : Connection} {pos : Nat} {name : Identifier} {shape : CatalogTable}
    {flex : List Bool} {q : Resolved.Query} {subs : List Resolved.Query}
    {value : Int} {frame : Database}

open LayoutAssignment

/-- For a main-slot CTAS with no private edit, no active snapshot
and replacement by the main setter, finishing any successful local
effect with default counts returns zero changes and advances. The
new session retains its clock, uses the resulting database, applies
default counts, installs plan bindings and settings, and clears both
snapshot and schema-change flag. Proof sketch: normalize the ordinary
transition, output, publication and trigger rebind in order. -/
private theorem SchemaPlan.finish_main_copy
    (plan : SchemaPlan) (profile : Profile) (c : SchemaConnection) (target : Connection)
    (value : Int) (index : Nat) (params : List Value) (frame db : Database)
    (stmt : plan.statement = .createTableAs pos name shape flex q subs)
    (main : plan.slot = .main) (edit : plan.privateEdit = none)
    (idle : c.state.snapshot = none) (snap : target.state.snapshot = none)
    (put : c.state.database.replace .main db = some (c.state.database.setMain db)) :
    ∃ x, plan.finish profile c target plan.statement value index params frame
      {effect := .ok db, ready := true} = .ok x ∧
      x.output = .done 0 ∧ (x.transition matches .next _) ∧
      x.next = { state := { c.state with
        database := (c.state.database.setMain db)
        snapshot := none
        triggers := some plan.bindings
        schemaChanged := false
        counters := target.state.counters.apply {} }, foreignKeys := plan.after.foreignKeys, recursiveTriggers := plan.after.recursiveTriggers } := by
  simp only [SchemaPlan.finish, stmt, advanceRun, advanceWith, SqlState.publish, Option.getD, SqlTransition.counted,
    SchemaConnection.companions, Output.ofStep, statementOutput, Connection.afterStep,
    SchemaConnection.publish, main, put, idle, snap, edit, SchemaConnection.installPrivate,
    SchemaConnection.rebind, haltError, Resolved.Statement.returnsRows, Option.bind, bind, pure,
    Option.isSome, Option.isNone, Bool.false_and, Bool.true_and, reduceCtorEq, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- For an idle main-slot CTAS without private edits, exchanging one
successful effect for another leaves the output unchanged and installs
the corresponding copy layout on the published successor. This assumes
the locations from {name}`SqliteSystem.copyLocations`, a lookup that
fixes the input system and handle, replacement by the main setter,
and that applying this lookup to the first resulting schema collection
gives the second. Both the handle session and the separate target connection
must have no active snapshot. Failed premises give no guarantee. This
applies to every pool, including repeated values.
Proof sketch: normalize both finishes. Transfer installation through
publication, using the copy locations to cover the file and all peers. -/
theorem SqliteSystem.copyOutcome_install
    (stmt : (p.livePlan h).statement = .createTableAs pos name shape flex q subs)
    (main : (p.livePlan h).slot = .main) (edit : (p.livePlan h).privateEdit = none)
    (idle : h.session.state.snapshot = none) (snap : target.state.snapshot = none)
    (put : ∀ db, h.session.state.database.replace .main db =
      some (h.session.state.database.setMain db))
    (locs : g.locations = s.copyLocations id h .main name)
    (db db' : Database) (pool : List (List Value))
    (witness : s.copyOutcome id h p profile target value index params frame (.ok db) = .ok answer) :
    let f := lookup (g.layout pool)
    let set := h.session.state.database.setMain
    install f s = s → onHandle f id h = h → schemas f (.live id) (set db) = set db' →
    s.copyOutcome id h p profile target value index params frame (.ok db') =
      .ok ⟨answer.output, install f answer.next⟩ := by
  intro f set sys handle place
  let finish := fun d => SchemaPlan.finish_main_copy (p.livePlan h) profile h.session target
    value index params frame d stmt main edit idle snap (put d)
  obtain ⟨x, hx, ox, tx, nx⟩ := finish db
  obtain ⟨y, hy, oy, ty, ny⟩ := finish db'
  unfold copyOutcome at witness ⊢
  simp only [hx, hy, Except.map, Except.ok.injEq] at witness ⊢
  subst answer
  have next : y.next = onConnection f id x.next := by
    unfold set at place
    simp only [nx, ny, onConnection, place]
    rfl
  have transfer := install_publishSession f s id h (p.livePlan h) p.wanted x y
    (tx.trans ty.symm) next (by
      intro file owner
      have eq : g = ⟨g.assignment, s.copyLocations id h .main name⟩ := by rw [← locs]
      unfold f
      rw [eq]
      exact s.copyLocations_mirror id h file name owner idle g.assignment
        {g.assignment with pool} _)
  rw [sys, handle] at transfer
  simp only [publishCopy, transfer, ox, oy]

/-- On an idle main-slot CTAS, a successful {name}`SqliteSystem.delayCopy`
with known statement, focus, clock and scan, no private edit, global
check or unique keys, admits precisely the same published alternatives
as installing each permutation of its pool on the returned system,
unless ordinary attempts start with an explicit coverage gap.
Replacement must agree with the main setter. Each layout must fix the
input system and handle and transform the witness schema collection
into the corresponding materialized one. No distinctness is required.
Proof sketch: recover effects and locations from
{name}`SqliteSystem.delayCopy_attempts`. For each permutation transport
the successful sample through {name}`SqliteSystem.copyOutcome_install`
before comparing ordinary membership in both directions. -/
theorem SqliteSystem.delayCopy_layouts
    (hit : s.delayCopy id h p profile clock index params = some (answer, g))
    (stmt : (p.livePlan h).statement = .createTableAs pos name shape flex q subs)
    (localOnly : (p.livePlan h).checkAll = false)
    (main : (p.livePlan h).slot = .main) (edit : (p.livePlan h).privateEdit = none)
    (idle : h.session.state.snapshot = none) (snap : target.state.snapshot = none)
    (focus : h.session.focus (p.livePlan h).slot = some target)
    (time : statementClock clock index (p.livePlan h).statement = some value)
    (scan : scanFrame (p.livePlan h).inputs h.session.state.database target.state.database = .ok frame)
    (free : (target.state.database.createTableWithSequence name shape).keys pos ⟨shape, []⟩ = [])
    (put : ∀ db, h.session.state.database.replace .main db =
      some (h.session.state.database.setMain db))
    (storage : ∀ pool, pool.Perm g.assignment.pool →
      let f := lookup (g.layout pool)
      let db := target.state.database.createTableWithSequence name shape
      let place := fun a : RowAssignment => h.session.state.database.setMain (db.setRows pos a.witness)
      install f s = s ∧ onHandle f id h = h ∧
        schemas f (.live id) (place g.assignment) = place {g.assignment with pool}) :
    ∃ attempts, (p.livePlan h).attempts h.session profile clock index params = .ok attempts ∧
      ((∀ out, out ∈ attempts.map (Except.map (s.publishCopy id h p)) ↔
        ∃ pool, pool.Perm g.assignment.pool ∧
          Except.ok ⟨answer.output, install (lookup (g.layout pool)) answer.next⟩ = out) ∨
       ∃ rest, attempts = .error unmodeledHere :: rest) := by
  obtain ⟨_, locs, witness, attempts, ordinary, alternatives⟩ :=
    delayCopy_attempts hit stmt localOnly focus time scan free
  refine ⟨attempts, ordinary, alternatives.imp_left ?_⟩
  intro members out
  rw [members]
  rw [main] at locs
  apply exists_congr
  intro pool
  apply and_congr_right
  intro perm
  obtain ⟨sys, handle, place⟩ := storage pool perm
  let db := target.state.database.createTableWithSequence name shape
  have result := copyOutcome_install stmt main edit idle snap put locs _
    (db.setRows pos (RowAssignment.witness {g.assignment with pool})) pool witness sys handle place
  exact iff_of_eq (congrArg (· = out) result)

end Belay.Sqlite.Model
