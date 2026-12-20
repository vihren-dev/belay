module

public import Belay.Sqlite.Model.Execution.Dispatch.SystemStep
import all Belay.Sqlite.Model.Execution.Dispatch.SystemStep
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! Each execution keeps its own connection and file images. -/

namespace Belay.Sqlite.Model.SqliteSystem

/-- After an update the selected handle contains the supplied successor.
Proof sketch: the lookup finds the new head of the handle list. -/
theorem connection_update (s : SqliteSystem) (id : Int) (h : SqliteHandle) (next : Connection) :
    (s.update id h next).connection id = some next := by
  unfold update
  split <;> simp [connection, List.lookup]

/-- A statement successor preserves every other committed file. This also applies to a
private memory connection, which has no file. Proof sketch: the update either keeps the
file list or replaces just the key of the selected handle. -/
theorem independent (s : SqliteSystem) (id : Int) (h : SqliteHandle) (next : Connection)
    (file : String) (different : h.file ≠ some file) :
    (s.update id h next).committed file = s.committed file := by
  unfold update
  split
  · rename_i key found _
    have ne : key ≠ file := fun eq => different (found.trans (congrArg some eq))
    have distinct : (file == key) = false := by simp [Ne.symm ne]
    simp only [store, committed]
    induction s.files with
    | nil => simp [List.lookup, distinct]
    | cons hd tail ih =>
      by_cases same : hd.1 = key
      · simp [List.lookup, same, distinct] at ih ⊢
        exact ih
      · simp [List.lookup, same, distinct] at ih ⊢
        rw [ih]
  · rfl

/-- An update that leaves the transaction open preserves all committed images.
Proof sketch: the saved image prevents publication. -/
theorem pending_private (s : SqliteSystem) (id : Int) (h : SqliteHandle) (next : Connection)
    (pending : next.state.snapshot.isSome) : (s.update id h next).files = s.files := by
  unfold update
  split
  · simp_all
  · rfl

/-- Reading back the selected connection after lifting a step gives the original
execution list. Proof sketch: each update puts its successor at the head. -/
theorem lift_project (s : SqliteSystem) (id : Int) (h : SqliteHandle) (step : RunStep) :
    ((SystemStep.lift (s.update id h) step).executions.map
      fun x => (x.output, x.next.connection id)) =
    (step.executions.map fun x => (x.output, some x.next)) := by
  cases step <;>
    simp [SystemStep.lift, SystemStep.executions, RunStep.executions, Function.comp_def, connection_update]

/-- For a live handle without competing locks, projecting every system successor to its output and connection
gives exactly the single-connection executions, in order. An unsupported step contributes
no executions on either side. Proof sketch: expand the lift and read back each successor. -/
theorem run_project (s : SqliteSystem) (id : Int) (h : SqliteHandle)
    (live : s.handles.lookup id = some h) (free : s.locks id h = [])
    (context : ResolveContext) (clock : Option Clock)
    (index : Nat) (statement : Syntax.Statement) (parameters : List Value) :
    ((s.run id context clock index statement parameters).executions.map
      fun x => (x.output, x.next.connection id)) =
    ((runScriptStep context clock index h.current statement parameters).executions.map
      fun x => (x.output, some x.next)) := by
  simp only [run, live, runScriptStep, runScriptStepWith]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  simp [dispatch, free, lift_project]

end Belay.Sqlite.Model.SqliteSystem
