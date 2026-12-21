module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.SqlState
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Execution.Dispatch.OutputSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The complete executions of a script (ADR 0019, D4, amended 2026-10-25). A statement can have
several possible executions ({name}`Belay.Sqlite.Model.RunStep.executions`), and a later statement
runs from the connection of the execution that reached it. A complete execution of a script is one
sequence of statement executions, one for each statement that it reached: it never combines the
output of one execution of a statement with the connection of another, and it never takes the first
statement from one execution and the second from another.
{name}`Belay.Sqlite.Model.runScriptFrom` is the traversal that follows the model's own execution
of each statement; this module lists all complete executions, and
{lit}`runScriptFrom_mem_runScriptAllFrom` shows that the traversal is one of them. -/

namespace Belay.Sqlite.Model

/-- The complete executions of the statements from a zero-based index on a connection, for a function
that gives the step of each statement ({name}`RunStep`) at its index on its connection. A statement
that ends the run gives one execution with the output {name}`Output.unmodeled`; a statement
that continues gives, for each of its executions, the executions of the rest from the connection of
that execution, each with the output of that execution first. The function argument lets a caller
run the executions of a statement that it describes itself. -/
def runScriptAllWith (step : Nat → Connection → Syntax.Statement × List Value → RunStep) :
    Nat → Connection → List (Syntax.Statement × List Value) → List ScriptRun
  | _, connection, [] => [{ outputs := [], connection }]
  | index, connection, entry :: rest =>
    match step index connection entry with
    | .ended reason => [{ outputs := [.unmodeled reason], connection }]
    | stepped@(.continued ..) =>
      stepped.executions.flatMap fun execution =>
        (runScriptAllWith step (index + 1) execution.next rest).map fun later =>
          { later with outputs := execution.output :: later.outputs }

/-- All complete executions of the statements with their values, from a zero-based index on the
connection, with an optional clock: {name}`runScriptAllWith` with the step {name}`runScriptStep`. -/
def runScriptAllFrom (context : ResolveContext) (clock : Option Clock) (index : Nat) (connection : Connection)
    (script : List (Syntax.Statement × List Value)) : List ScriptRun :=
  runScriptAllWith (fun index connection (statement, parameters) =>
    runScriptStep context clock index connection statement parameters) index connection script

/-- For every context, optional clock, index, connection and statements with their values, the run of
the model's own traversal ({name}`runScriptFrom`) is one of the complete executions
({name}`runScriptAllFrom`). It holds also when a statement has more than one execution, because the
first execution of each step is the model's own. Proof sketch: induction on the statements; the model's
own execution is the first execution of the step, and the rest of the traversal is one of the
executions from its connection. -/
theorem runScriptFrom_mem_runScriptAllFrom (context : ResolveContext) (clock : Option Clock) :
    ∀ (index : Nat) (connection : Connection) (script : List (Syntax.Statement × List Value)),
      runScriptFrom context clock index connection script ∈ runScriptAllFrom context clock index connection script
  | _, _, [] => by simp [runScriptFrom, runScriptAllFrom, runScriptAllWith]
  | index, connection, (statement, parameters) :: rest => by
    unfold runScriptFrom runScriptAllFrom
    cases step : runScriptStep context clock index connection statement parameters with
    | ended reason => simp [runScriptAllWith, step]
    | continued output next others =>
      simp only [runScriptAllWith, step, RunStep.executions, List.flatMap_cons, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, by simpa [runScriptAllFrom] using runScriptFrom_mem_runScriptAllFrom context clock (index + 1) next rest, rfl⟩

/-- For every context, optional clock, index, connection and statements with their values, the first
of the complete executions ({name}`runScriptAllFrom`) is the run of the model's own traversal
({name}`runScriptFrom`). So a script always has an execution, and the first one is the one that a
prediction reports. Proof sketch: induction on the statements; the first execution of a step is the
model's own, and the executions of the rest from its connection begin with the model's own traversal
of the rest. -/
theorem runScriptAllFrom_head (context : ResolveContext) (clock : Option Clock) :
    ∀ (index : Nat) (connection : Connection) (script : List (Syntax.Statement × List Value)),
      (runScriptAllFrom context clock index connection script).head? =
        some (runScriptFrom context clock index connection script)
  | _, _, [] => by simp [runScriptFrom, runScriptAllFrom, runScriptAllWith]
  | index, connection, (statement, parameters) :: rest => by
    unfold runScriptFrom runScriptAllFrom
    cases step : runScriptStep context clock index connection statement parameters with
    | ended reason => simp [runScriptAllWith, step]
    | continued output next others =>
      have inner := runScriptAllFrom_head context clock (index + 1) next rest
      unfold runScriptAllFrom at inner
      simp only [runScriptAllWith, step, RunStep.executions, List.flatMap_cons]
      cases tail : runScriptAllWith (fun index connection (entry : Syntax.Statement × List Value) =>
          runScriptStep context clock index connection entry.1 entry.2) (index + 1) next rest with
      | nil => simp [tail] at inner
      | cons head more =>
        rw [tail] at inner
        simp only [List.head?_cons, Option.some.injEq] at inner
        subst inner
        simp


/-- For any step function, the only execution of an empty script keeps the
connection and emits nothing. Proof sketch: use the empty case. -/
theorem runScriptAllWith_nil (step : Nat → Connection → Syntax.Statement × List Value → RunStep)
    (index : Nat) (connection : Connection) :
    runScriptAllWith step index connection [] = [{ outputs := [], connection }] := by
  rfl

/-- For each nonempty script, an ended step emits its reason. A continuing step
pairs each execution with the remaining runs from its own connection.
Proof sketch: unfold one step of the traversal. -/
theorem runScriptAllWith_cons (step : Nat → Connection → Syntax.Statement × List Value → RunStep)
    (index : Nat) (connection : Connection) (entry : Syntax.Statement × List Value)
    (rest : List (Syntax.Statement × List Value)) :
    runScriptAllWith step index connection (entry :: rest) =
      match step index connection entry with
      | .ended reason => [{ outputs := [.unmodeled reason], connection }]
      | stepped@(.continued ..) =>
        stepped.executions.flatMap fun execution =>
          (runScriptAllWith step (index + 1) execution.next rest).map fun later =>
            { later with outputs := execution.output :: later.outputs } := by
  rfl

/-- The complete runs from any connection use the statement step with the
given context and clock. Proof sketch: unfold the wrapper. -/
theorem runScriptAllFrom_with (context : ResolveContext) (clock : Option Clock) (index : Nat)
    (connection : Connection) (script : List (Syntax.Statement × List Value)) :
    runScriptAllFrom context clock index connection script =
      runScriptAllWith (fun i c (statement, parameters) =>
        runScriptStep context clock i c statement parameters) index connection script := by
  rfl

/-- Each continuing step lists its chosen execution first, followed by its
alternatives in order. Proof sketch: use the continuing case. -/
theorem RunStep.executions_continued (output : Output) (next : Connection) (others : List StatementExecution) :
    (RunStep.continued output next others).executions = { output, next } :: others := by
  rfl

/-- For any statement, a custom step agrees with the model under a relation
when both its early exits and its handling of a run preserve that relation.
Proof sketch: split resolution, clock, counter and readiness checks. -/
theorem runScriptStepWith_rel {α : Type} (rel : α → RunStep → Prop) (ended : String → α)
    (ran : Resolved.Statement → ResolveState → Int → StatementRun → SqlTransition → α)
    (context : ResolveContext) (clock : Option Clock) (index : Nat) (connection : Connection)
    (statement : Syntax.Statement) (parameters : List Value)
    (stop : ∀ reason, rel (ended reason) (.ended reason))
    (go : ∀ s after value run transition, rel (ran s after value run transition)
      (ranScriptStep index parameters connection s after value run transition)) :
    rel (runScriptStepWith ended ran context clock index connection statement parameters)
      (runScriptStep context clock index connection statement parameters) := by
  simp only [runScriptStep, runScriptStepWith]
  repeat' split
  all_goals first | apply stop | apply go

/-! The counters after a transition (ADR 0024, D2): a transition that continues takes the
counters after the counts of its statement. -/
/-- For every transition, counting the counts of a statement that leaves the counters gives the
same transition. Proof sketch: a halt stays, and {name}`Counters.apply` preserves each field of a continuing state. -/
@[simp] theorem SqlTransition.counted_default (transition : SqlTransition) : transition.counted {} = transition := by
  cases transition <;> simp [SqlTransition.counted]

/-- For every transition, counts and outcome, the transition with the counts applied halts with the
outcome exactly when the transition halts with it. Proof sketch: case analysis on the
transition. -/
@[simp] theorem SqlTransition.counted_eq_halt {counts : Counts} {transition : SqlTransition} {outcome : Outcome} :
    transition.counted counts = .halt outcome ↔ transition = .halt outcome := by
  cases transition <;> simp [SqlTransition.counted]

/-- For every transition, counts and state, the transition with the counts applied continues with
the state exactly when the transition continues with a state whose counters, after the counts,
are the counters of the state, and which is otherwise the same. Proof sketch: case analysis on the
transition. -/
theorem SqlTransition.counted_eq_next {counts : Counts} {transition : SqlTransition} {next : SqlState} :
    transition.counted counts = .next next ↔
      ∃ state, transition = .next state ∧ next = { state with counters := state.counters.apply counts } := by
  cases transition <;> simp [SqlTransition.counted, eq_comm]

/-! Agreement of the current and saved catalogs recovers the connection’s resolution state. -/

/-- For every state and resolution state: if the state agrees with the resolution state
({name}`SqlState.Agrees`), the connection with the state and the resolution state's settings
has that resolution state. Proof sketch: the catalogs and the saved catalogs are equal by the
agreement, and the settings are the resolution state's; the structures are then equal field by
field. -/
theorem Connection.resolveState_of_agrees {state : SqlState} {target : ResolveState} (agrees : state.Agrees target) :
    ({ state, foreignKeys := target.foreignKeys, recursiveTriggers := target.recursiveTriggers } : Connection).resolveState = target := by
  obtain ⟨catalog, saved⟩ := agrees
  cases target
  simp_all [Connection.resolveState]

end Belay.Sqlite.Model
