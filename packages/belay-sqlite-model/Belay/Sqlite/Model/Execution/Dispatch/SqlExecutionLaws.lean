module

public import Belay.Sqlite.Model.Execution.Dispatch.SqlAdvance
public import Belay.Sqlite.Model.Execution.Dispatch.SqlExecution
public import Belay.Sqlite.Model.Execution.Dispatch.SupportedSql
import all Belay.Sqlite.Model.Execution.Dispatch.SqlAdvance
import all Belay.Sqlite.Model.Execution.Dispatch.SqlExecution
import all Belay.Sqlite.Model.Execution.Dispatch.SupportedSql

public section

set_option doc.verso true

/-! Laws describing which outcomes a profile permits for script execution. -/

namespace Belay.Sqlite.Model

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

end Belay.Sqlite.Model
