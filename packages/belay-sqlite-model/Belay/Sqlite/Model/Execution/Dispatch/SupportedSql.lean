module

public import Belay.Sqlite.Model.Execution.State.SqlState
import Belay.Sqlite.Model.Execution.Dispatch.AdvanceRun
import Belay.Sqlite.Model.Execution.Dispatch.StatementReady -- shake: keep (Verso reference to statementReady)
import Belay.Sqlite.Model.Execution.Dispatch.StatementStep

public section

set_option doc.verso true

/-! The steps of script-directed SQL execution of resolved statements. Each statement runs
at the clock value that the state's clock assignment gives for its position;
{lit}`SqlExecution.lean` chooses the assignment. BEGIN records the
committed snapshot; an explicit COMMIT/ROLLBACK, or an INSERT that fails with the
ROLLBACK algorithm, changes transaction state. Other statement errors stop execution
without inferring connection closure, framework cleanup, or transaction rollback. A statement
that continues also gives the counters of the connection their new values (ADR 0024). -/
namespace Belay.Sqlite.Model

/-- Check {name}`statementReady` at every reached statement and follow the actual
transition, both from one run of the statement ({name}`runStatement`). After a halt,
unreachable statements impose no obligation. An empty script passes. -/
def supportedSqlFrom (position : Nat) (script : List (Resolved.Statement × List Value)) (state : SqlState) : Bool :=
  match script with
  | [] => true
  | (statement, parameters) :: rest =>
    let run := SqlState.statementRun state (state.clock position) parameters statement
    run.ready &&
    match advanceRun position statement state run with
    | .halt _ => true
    | .next next => supportedSqlFrom (position + 1) rest next

end Belay.Sqlite.Model
