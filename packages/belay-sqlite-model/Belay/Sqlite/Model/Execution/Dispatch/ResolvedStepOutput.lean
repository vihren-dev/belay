module

public import Belay.Sqlite.Model.Execution.State.Clock
public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.Output
import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import Belay.Sqlite.Model.Execution.Dispatch.StepOutput
import Belay.Sqlite.Model.Execution.Dispatch.StatementStep
import Belay.Sqlite.Model.Execution.State.RunMessages
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! Output construction for resolved statements, including modeled and unsupported executions. -/

namespace Belay.Sqlite.Model

/-- The output of a resolved statement at a zero-based index on the connection with the values
bound to its parameters, as {name}`runScriptStep` gives it: {name}`clockUnmodeled` for a statement
that reads a clock that the run does not have, {name}`counterUnknownReason` for an unknown counter,
{name}`unmodeledHere` for a statement that fails the support check, and otherwise
{name}`Output.ofStep` of its run and its transition. The optional {lit}`initial` database is the one that the
sources of the initial origin of a query read; with none, as in {name}`runScriptStep`, such a source gives no rows
and the output is not modeled. -/
def resolvedStepOutput (clock : Option Clock) (index : Nat) (connection : Connection) (parameters : List Value)
    (resolved : Resolved.Statement) (initial : Option Database := none) : Output :=
  match statementClock clock index resolved with
  | none => .unmodeled clockUnmodeled
  | some value => match connection.state.counters.firstUnknown resolved.counterReads with
    | some kind => .unmodeled (counterUnknownReason kind)
    | none =>
      let run := connection.state.statementRun value parameters resolved initial
      if !run.ready then .unmodeled unmodeledHere
      else Output.ofStep value parameters resolved connection.state run (advanceRun index resolved connection.state run) initial

/-- Compute a statement's output using the given state for name resolution and the supplied
connection for execution. This allows a known catalog to determine the statement while the
database rows and counters of the actual connection are still variables. -/
def statementOutputAt (context : ResolveContext) (schema : ResolveState) (statement : Syntax.Statement)
    (clock : Option Clock) (index : Nat) (connection : Connection) (parameters : List Value) : Output :=
  match resolveStatement context schema statement with
  | .error restriction => .unmodeled restriction.reason
  | .ok (resolved, _) => resolvedStepOutput clock index connection parameters resolved

end Belay.Sqlite.Model
