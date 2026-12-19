module

public import Belay.Sqlite.Model.Execution.State.Clock
public import Belay.Sqlite.Model.Execution.State.Outcome
import Belay.Sqlite.Model.Execution.Dispatch.SqlAdvance
import Belay.Sqlite.Model.Execution.Dispatch.SupportedSql
import Belay.Sqlite.Model.Execution.State.StatementClock

public section

set_option doc.verso true

/-! Script-directed SQL execution of resolved statements with the clock (ADR 0012, amendment
5, slice 6e2; ADR 0013, D6). Each statement sees one clock value, which a clock assignment
gives for its position; evaluation takes it as a parameter ({lit}`SqlState.clock`). The
execution relation relates a script to the outcome of every clock assignment, so a
verification target quantifies over every clock value of every statement (ADR 0012, owner
decision 8). A statement that reads no clock ({lit}`Resolved.Statement.readsClock`) runs at
the clock value 0, which it does not read, so a script that reads no clock has the outcome
of {lit}`runSql` at every clock assignment. -/

namespace Belay.Sqlite.Model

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
