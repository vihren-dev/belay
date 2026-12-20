module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.System

public section

set_option doc.verso true

/-! Execute one complete statement at a time. A successor includes every connection so
that later observations constrain the same execution. -/

namespace Belay.Sqlite.Model

/-- One possible response paired with all the state after that response. -/
structure SystemExecution where
  /-- The result seen by the caller. -/
  output : Output
  /-- The successor shared by all handles. -/
  next : SqliteSystem

/-- One sequential call. An SQL error has a successor. A restriction ends this execution. -/
inductive SystemStep where
  /-- The model traversal followed by any other permitted executions. -/
  | continued (output : Output) (next : SqliteSystem) (others : List SystemExecution)
  /-- The model cannot determine the effects of this operation. -/
  | ended (reason : String)

/-- Enumerate all represented outcomes, with the model traversal first. -/
def SystemStep.executions : SystemStep → List SystemExecution
  | .continued output next others => { output, next } :: others
  | .ended _ => []

/-- Apply the same surrounding state to each possible execution of a statement. -/
def SystemStep.lift (publish : Connection → SqliteSystem) : RunStep → SystemStep
  | .ended reason => .ended reason
  | .continued output next others =>
    .continued output (publish next) (others.map fun x => ⟨x.output, publish x.next⟩)

/-- Execute one statement on the selected handle. Use the same context, clock, position
and bindings as {name}`runScriptStep`. For example, use index zero and no bindings for
the first constant query. -/
def SqliteSystem.run (s : SqliteSystem) (id : Int) (context : ResolveContext) (clock : Option Clock)
    (index : Nat) (statement : Syntax.Statement) (parameters : List Value) : SystemStep :=
  match s.handles.lookup id with
  | none => .ended "Unknown connection. Execute on a live handle."
  | some h => .lift (s.update id h) (runScriptStep context clock index h.current statement parameters)

end Belay.Sqlite.Model
