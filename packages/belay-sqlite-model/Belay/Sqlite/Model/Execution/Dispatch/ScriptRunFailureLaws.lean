module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Execution.Dispatch.StepOutput
public import Belay.Sqlite.Model.Execution.State.StatementOutput
public import Belay.Sqlite.Model.Query.Steps.PermittedRun
import all Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.InsertSelectAlternativesLaws
import all Belay.Sqlite.Model.Execution.Dispatch.PossibleOutput
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRunContinuedLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRunSingletonLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StatementExecution
import all Belay.Sqlite.Model.Execution.Dispatch.StatementOutput
import all Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import all Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import all Belay.Sqlite.Model.Execution.State.Clock
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementOutput
import all Belay.Sqlite.Model.Execution.State.StatementRun

public section

set_option doc.verso true

/-! The error of a statement whose output in a run ({name}`Belay.Sqlite.Model.runScriptStep`) is
{name}`Belay.Sqlite.Model.Output.error`, so that a diagnostic can give its message. The output
keeps only the result code; {lit}`runScriptStepFailure` gives the error, and
two theorems tie it to the output in both directions. -/

namespace Belay.Sqlite.Model

/-- The error of a statement that fails with the values bound to its parameters on the
connection, with an optional clock, with the statement as it resolves. It takes the same steps
as {name}`runScriptStep`: it resolves the statement, takes its clock value
({name}`statementClock`), runs the statement with the values at that value
({name}`SqlState.statementRun`) and advances with {name}`advanceRun`, and gives the error with which
the transition stops ({name}`haltError`). It is
{lean}`(none : Option (Resolved.Statement × ExecutionError))` for a statement that has a
restriction, reads the clock in a run without a clock, reads a counter that the connection does
not know, fails the support check or does not
stop with an error. A diagnostic uses it to tell which error the output {name}`Output.error`
of the run has. -/
def runScriptStepFailure (context : ResolveContext) (clock : Option Clock) (index : Nat) (connection : Connection)
    (statement : Syntax.Statement) (parameters : List Value) : Option (Resolved.Statement × ExecutionError) :=
  match resolveStatement context connection.resolveState statement with
  | .error _ => none
  | .ok (resolved, _) =>
    match statementClock clock index resolved with
    | none => none
    | some value => match connection.state.counters.firstUnknown resolved.counterReads with
      | some _ => none
      | none =>
        let run := connection.state.statementRun value parameters resolved
        if !run.ready then none
        else (haltError (advanceRun index resolved connection.state run)).map ((resolved, ·))

/-- For every list of results and code, {name}`Output.ofResults` of the results is not
{name}`Output.error` of the code. Proof sketch: each case of the sort gives
{name}`Output.rows`, {name}`Output.unmodeled` or {name}`Output.oneOf`. -/
theorem Output.ofResults_ne_error (results : List (Bags.Ranked (List Value))) (code : Nat) :
    Output.ofResults results ≠ .error code := by
  unfold Output.ofResults
  split <;> simp

/-- For every clock, list of values, statement, state, run and transition: if {name}`Output.ofStep`
gives
{name}`Output.error` with a code, then the transition stops with an error
({name}`haltError`) whose {name}`ExecutionError.primaryCode` is that code. Proof sketch: split
each match of {name}`Output.ofStep`; only the case of an error that is not
{name}`ExecutionError.unmodeled` gives {name}`Output.error`, and a query's output is not one
({name}`Output.ofResults_ne_error`). -/
theorem Output.ofStep_error {clock : Int} {parameters : List Value} {statement : Resolved.Statement}
    {before : SqlState} {run : StatementRun} {transition : SqlTransition} {code : Nat}
    (output : Output.ofStep clock parameters statement before run transition = .error code) :
    ∃ failure, haltError transition = some failure ∧ failure.primaryCode = code := by
  unfold Output.ofStep at output
  split at output <;> (repeat' split at output) <;> simp_all [Output.ofResults_ne_error, Output.bag]

/-- For every context, optional clock, index, connection, statement, list of values, code and
connection {lit}`next`: if {name}`runScriptStep` with the clock and the values gives the output {name}`Output.error`
with the code and continues with {lit}`next`, then {name}`runScriptStepFailure` with the clock and
the values gives some resolved statement and error, and the
error's {name}`ExecutionError.primaryCode` is that code. So the error that a diagnostic names is
the one of the run's output. Proof sketch: both functions take the same steps; the output is
{name}`Output.error` only for a transition that stops with an error of that code
({name}`Output.ofStep_error`). -/
theorem runScriptStep_error_failure {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection next : Connection} {statement : Syntax.Statement} {parameters : List Value} {code : Nat}
    {others : List StatementExecution}
    (step : runScriptStep context clock index connection statement parameters = .continued (.error code) next others) :
    ∃ resolved failure, runScriptStepFailure context clock index connection statement parameters =
      some (resolved, failure) ∧ failure.primaryCode = code := by
  obtain ⟨resolved, after, value, resolution, valued, unknown, ready, ofStep, _, _, _⟩ := runScriptStep_continued_spec step
  obtain ⟨failure, halted, primary⟩ := Output.ofStep_error ofStep
  refine ⟨resolved, failure, ?_, primary⟩
  unfold runScriptStepFailure
  simp [resolution, valued, unknown, ready, halted]

end Belay.Sqlite.Model
