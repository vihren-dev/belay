module

public import Belay.Sqlite.Model.Execution.State.Connection
public import Belay.Sqlite.Model.Execution.State.SqlState
import Belay.Sqlite.Model.Execution.Dispatch.ScriptExecution
import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics -- shake: keep (Verso reference to statementReady)

public section

set_option doc.verso true

/-! The steps of script-directed SQL execution of resolved statements. Each statement runs
at the clock value that the state's clock assignment gives for its position;
{lit}`scriptClock` chooses the assignment. BEGIN records the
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

/-! Script-directed SQL execution of resolved statements with the clock (ADR 0012, amendment
5, slice 6e2; ADR 0013, D6). Each statement sees one clock value, which a clock assignment
gives for its position; evaluation takes it as a parameter ({lit}`SqlStateData.clock`). The
execution relation relates a script to the outcome of every clock assignment, so a
verification target quantifies over every clock value of every statement (ADR 0012, owner
decision 8). A statement that reads no clock ({lit}`Resolved.Statement.readsClock`) runs at
the clock value 0, which it does not read, so a script that reads no clock has the outcome
of {lit}`runSql` at every clock assignment. -/

/-- The clock assignment with which a script runs: the clock value of the assignment for a
statement that reads the clock ({name}`Resolved.Statement.readsClock`), and 0 for every
other position. -/
def scriptClock (clock : Clock) (script : List Resolved.Statement) : Clock := fun position =>
  if (script[position]?).any Resolved.Statement.readsClock then clock position else 0

/-- Execute a resolved script, each statement with the values bound to its parameters, from
position zero outside a transaction under a clock assignment, with the clock values of
{name}`scriptClock` of its statements. -/
def runSqlAt (clock : Clock) (script : List (Resolved.Statement × List Value)) (database : Database) : Outcome :=
  runSqlFrom 0 script { database := database, clock := scriptClock clock (script.map (·.1)) }

/-- For the supplied script, each statement with the values bound to its parameters, and
database, and every clock assignment, the reached-statement data check
{name}`supportedSqlFrom` of the script with the clock values of {name}`scriptClock` of its
statements returns true. This does not assert native refinement or successful
execution. A verification target proves this obligation for every admitted database; it
is not an extra unproved premise. -/
def SupportedSql (script : List (Resolved.Statement × List Value)) (database : Database) : Prop :=
  ∀ clock : Clock,
    supportedSqlFrom 0 script { database := database, clock := scriptClock clock (script.map (·.1)) } = true

/-- Relate each profile, script (each statement with the values bound to its parameters) and
starting database to the outcome of every clock assignment ({name}`runSqlAt`). Every profile currently has this same semantics; the profile
remains bound into verification inputs. -/
inductive ProfileExecutes : Profile → List (Resolved.Statement × List Value) → Database → Outcome → Prop where
  /-- The computed SQL result under a clock assignment is related for every profile, script
  and database. -/
  | evaluated (clock : Clock) : ProfileExecutes profile script database (runSqlAt clock script database)

/-- Whether at least one statement of the script reads the clock
({name}`Resolved.Statement.readsClock`). -/
def scriptReadsClock (script : List Resolved.Statement) : Bool :=
  script.any Resolved.Statement.readsClock

end Belay.Sqlite.Model
