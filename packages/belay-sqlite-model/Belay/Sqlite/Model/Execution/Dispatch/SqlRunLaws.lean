module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
public import Belay.Sqlite.Model.Execution.Dispatch.SqlExecution
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.State.Connection
import Belay.Sqlite.Model.Execution.State.ScriptRunAllLaws
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import Belay.Sqlite.Model.Resolution.Write.BackfillLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import all Belay.Sqlite.Model.Execution.Dispatch.SqlExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Frame.ConnectionStateLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.ScriptRunAllLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Laws connecting one-statement transitions with their effect, counters, and subsequent connection state. -/

namespace Belay.Sqlite.Model

/-- For every position, statement, values, state and next state: if {name}`advance` continues
with the next state, then {name}`advanceWith` of the effect ({name}`literalStep`) continues with a
state, and the next state is that state with the counters after the counts of the run. Proof
sketch: {name}`SqlTransition.counted_eq_next`. -/
theorem advance_eq_next {position : Nat} {statement : Resolved.Statement} {parameters : List Value} {state next : SqlState}
    (continued : advance position statement parameters state = .next next) :
    ∃ transitioned, advanceWith position statement state
        ((SqlState.statementRun state (state.clock position) parameters statement).effect) = .next transitioned ∧
      next = { transitioned with
        counters := transitioned.counters.apply (SqlState.statementRun state (state.clock position) parameters statement).counts } :=
  SqlTransition.counted_eq_next.mp continued

/-! Laws describing which outcomes a profile permits for script execution. -/

/-- For every profile, script and starting database, there exists a related outcome. The
computed result at any clock assignment supplies the witness, including empty scripts,
errors and pending transactions; outcome coverage is never vacuous. -/
theorem ProfileExecutes.total (profile : Profile) (script : List (Resolved.Statement × List Value))
    (database : Database) : ∃ outcome, ProfileExecutes profile script database outcome :=
  ⟨_, .evaluated fun _ => 0⟩

/-- For every related execution, there is a clock assignment under which its outcome is the
computed {name}`runSqlAt` result for the same script and starting database. The proof
inspects the relation constructor; there are no additional hypotheses. -/
theorem ProfileExecutes.result (execution : ProfileExecutes profile script database outcome) :
    ∃ clock, runSqlAt clock script database = outcome := by
  cases execution with
  | evaluated clock => exact ⟨clock, rfl⟩

/-- For every clock assignment and every script that does not read the clock, the clock
assignment of the script ({name}`scriptClock`) is 0 at every position. Proof sketch: a
position in the script holds a statement that does not read the clock, and a position
past its end has no statement. -/
theorem scriptClock_of_readsClock (clock : Clock) (script : List Resolved.Statement)
    (free : scriptReadsClock script = false) : scriptClock clock script = fun _ => 0 := by
  funext position
  simp only [scriptReadsClock, List.any_eq_false, Bool.not_eq_true] at free
  simp only [scriptClock]
  cases found : script[position]? with
  | none => rfl
  | some statement => simp [free statement (List.mem_of_getElem? found)]

/-- For every clock assignment, database and script with values whose statements do not read
the clock, the execution under the clock assignment is {name}`runSql`. Proof sketch:
{name}`scriptClock_of_readsClock` turns the script's assignment into 0 at every position,
which is the default clock assignment of the state that {name}`runSql` starts from. -/
theorem runSqlAt_of_readsClock (clock : Clock) (script : List (Resolved.Statement × List Value)) (database : Database)
    (free : scriptReadsClock (script.map (·.1)) = false) : runSqlAt clock script database = runSql script database := by
  rw [runSqlAt, scriptClock_of_readsClock clock _ free]
  rfl

/-- For every script with values whose statements do not read the clock and every database: if
the support check
{name}`supportedSqlFrom` passes, the script is supported at every clock assignment. Proof
sketch: {name}`scriptClock_of_readsClock` turns every clock assignment of the script into 0 at
every position, so the support check at each assignment is the check at the zero clock, which
passes. -/
theorem SupportedSql.of_readsClock {script : List (Resolved.Statement × List Value)} {database : Database}
    (free : scriptReadsClock (script.map (·.1)) = false) (supported : supportedSqlFrom 0 script { database := database } = true) :
    SupportedSql script database := fun clock => by
  rw [scriptClock_of_readsClock clock _ free]
  exact supported

/-- For every related execution of a script with values whose statements do not read the
clock, its outcome is
the computed {name}`runSql` result. -/
theorem ProfileExecutes.result_of_readsClock (free : scriptReadsClock (script.map (·.1)) = false)
    (execution : ProfileExecutes profile script database outcome) : runSql script database = outcome := by
  obtain ⟨clock, executed⟩ := execution.result
  rw [← executed]
  exact (runSqlAt_of_readsClock clock script database free).symm

/-- For every profile, database and script with values whose statements do not read the clock,
the computed
{name}`runSql` result is a related execution: it is the outcome at every clock assignment. -/
theorem ProfileExecutes.of_readsClock (free : scriptReadsClock (script.map (·.1)) = false) :
    ProfileExecutes profile script database (runSql script database) := by
  rw [← runSqlAt_of_readsClock (fun _ => 0) script database free]
  exact .evaluated _

/-! Schema-only proof laws for the full SQL executor. Keeping these guarded
conveniences separate leaves the statement and transaction semantics in one module. -/

/-- For every clock value, counters, list of values, statement, database, reason and kept database: if
{name}`step` fails with the reason and the kept database, the kept database is the input database.
Proof sketch: every error branch of {name}`step` keeps its input. -/
theorem step_error_keeps {clock : Int} {counters : Counters} {parameters : List Value} {statement : Resolved.Statement}
    {database kept : Database} {reason : ExecutionError}
    (failed : step clock counters parameters statement database = .error (reason, kept)) : kept = database := by
  cases statement <;> simp only [step, dispatchedEffect, queryEffect] at failed
  all_goals (repeat' split at failed)
  all_goals first | (cases failed; rfl) | cases failed

/-- For every position, list of values and idle database, a guarded schema statement with the
values uses the primitive transition at the clock value 0 with the values: success continues with the result, and an error halts with the
error at the position over the input database. The proof splits on the statement, uses
the guard to exclude transaction control and literal-write constructors, and
{name}`step_error_keeps` for the database of an error. -/
theorem advance_schemaOnly
    (guard : SchemaOnly [statement]) :
    advance position statement parameters { database := database } =
      match step 0 {} parameters statement database with
      | .ok result => .next { database := result }
      | .error (reason, _) => .halt (.failure position reason database) := by
  have first := guard statement (by simp)
  have reads := Resolved.Statement.counterReads_definition first
  have ordinary : advance position statement parameters { database := database } =
      ({ database := database } : SqlState).publish position (step 0 {} parameters statement database) := by
    rcases Resolved.Statement.definition_cases first with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      simp [advance, advanceRun, SqlState.statementRun, reads, runStatement, advanceWith]
  rw [ordinary]
  cases stepped : step 0 {} parameters statement database with
  | ok result => rfl
  | error failure =>
    obtain ⟨reason, kept⟩ := failure
    have same := step_error_keeps stepped
    subst same
    simp [SqlState.publish]

/-!
```lean
example : Belay.Sqlite.Model.SchemaOnly [] := by
  intro statement member
  simp at member
example : ¬ Belay.Sqlite.Model.SchemaOnly [Belay.Sqlite.Model.Resolved.Statement.begin] := by
  intro guard
  exact absurd (guard .begin (by simp)) (by simp [Belay.Sqlite.Model.Resolved.Statement.kind_begin])
```
-/

/-! Equations for comparing a pass over the statements with SQL execution. -/

/-- At each position, advancing uses the statement run at that position's clock.
Proof sketch: unfold the single step. -/
theorem advance_eq (position : Nat) (statement : Resolved.Statement) (parameters : List Value) (state : SqlState) :
    advance position statement parameters state =
      advanceRun position statement state (SqlState.statementRun state (state.clock position) parameters statement) := by
  rfl

/-- Each resolved script starts at position zero with the given database and no open transaction.
Proof sketch: unfold the initial state wrapper. -/
theorem runSql_eq (script : List (Resolved.Statement × List Value)) (database : Database) :
    runSql script database = runSqlFrom 0 script { database := database } := by
  rfl

/-- An empty script needs no support checks at any position or state.
Proof sketch: use the empty case of the recursion. -/
theorem supportedSqlFrom_nil (position : Nat) (state : SqlState) :
    supportedSqlFrom position [] state = true := by
  rfl

/-- At each position, the current statement must be ready. Only a continuing
transition requires support for the remaining statements in the next state.
Proof sketch: unfold one step of the support check. -/
theorem supportedSqlFrom_cons (position : Nat) (statement : Resolved.Statement) (parameters : List Value)
    (rest : List (Resolved.Statement × List Value)) (state : SqlState) :
    supportedSqlFrom position ((statement, parameters) :: rest) state =
      ((SqlState.statementRun state (state.clock position) parameters statement).ready &&
        match advanceRun position statement state
            (SqlState.statementRun state (state.clock position) parameters statement) with
        | .halt _ => true
        | .next next => supportedSqlFrom (position + 1) rest next) := by
  rfl

end Belay.Sqlite.Model
