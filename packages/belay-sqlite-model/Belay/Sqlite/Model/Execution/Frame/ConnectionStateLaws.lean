module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
public import Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Laws of the connection state ({lit}`SqlState.lean`): what {lit}`SqlState.failed` gives
for each error, and the error of an outcome. -/

namespace Belay.Sqlite.Model

/-- For every database, position, reason and result database, the failure of an idle
state is the plain failure. Proof sketch: without a snapshot both branches of the reason
test finish to the failure itself. -/
@[simp] theorem SqlState.failed_idle (current : Database) (position : Nat) (reason : ExecutionError)
    (database : Database) : ({ database := current } : SqlState).failed position reason database =
      .failure position reason database := by
  unfold SqlState.failed SqlState.finish
  split <;> rfl

/-- The error of an outcome: the reason of a failure, the error of a pending result, or
none. -/
def Outcome.error? : Outcome → Option ExecutionError
  | .success _ => none
  | .failure _ reason _ => some reason
  | .pending _ _ error => error.map (·.2)

/-- For every state, position, reason and database, the error of
{name}`SqlState.failed` is the reason. Proof sketch: split on the transaction rollback test and the
snapshot; each branch is the failure, or the pending result that carries its reason. -/
theorem SqlState.failed_error (state : SqlState) (position : Nat) (reason : ExecutionError) (database : Database) :
    (state.failed position reason database).error? = some reason := by
  unfold SqlState.failed SqlState.finish
  split <;> (try split) <;> (try split) <;> simp_all [Outcome.error?]

/-- For every state, position, reason other than ROLLBACK or {lit}`SQLITE_FULL` and database:
{name}`SqlState.failed` has that database as its visible database, and the saved snapshot
when present, or else that database, as its persisted database. Proof sketch: the
transaction rollback test fails, so the result is {name}`SqlState.finish` of the failure; split on the
snapshot. -/
theorem SqlState.failed_database (state : SqlState) (position : Nat) (reason : ExecutionError) (database : Database)
    (other : reason ≠ .constraintRollback) (notFull : reason ≠ .databaseFull) :
    (state.failed position reason database).database = database ∧
    (state.failed position reason database).persistedDatabase = state.snapshot.getD database := by
  cases h : state.snapshot <;>
    simp [SqlState.failed, other, notFull, SqlState.finish, h, Outcome.database, Outcome.persistedDatabase]

/-- For every state, position and database, a ROLLBACK or {lit}`SQLITE_FULL` failure has the
saved snapshot when present, or else that database, as its visible and persisted database.
Proof sketch: the transaction rollback test holds. Split on the snapshot. -/
theorem SqlState.failed_rollback (state : SqlState) (position : Nat) (database : Database)
    {reason : ExecutionError} (rollback : reason = .constraintRollback ∨ reason = .databaseFull) :
    (state.failed position reason database).database = state.snapshot.getD database ∧
    (state.failed position reason database).persistedDatabase = state.snapshot.getD database := by
  unfold SqlState.failed
  simp only [rollback, ite_true]
  cases h : state.snapshot <;> simp [SqlState.finish, h, Outcome.database, Outcome.persistedDatabase]

/-- For every connection, resolution state, counts, position, error other than
{lean}`ExecutionError.constraintRollback` or {lean}`ExecutionError.databaseFull` and database: the connection after the failure of the statement with the
error and the database ({name}`SqlState.failed`) is the connection after the write of the database with the counts
({name}`Connection.afterWrite`), with the settings of the resolution state. In plain words, such a failure keeps
the snapshot of an open transaction and the clock assignment, stores the database, and applies the counts to the
counters of the connection. Proof sketch:
split on the snapshot; {name}`SqlState.finish` gives a failure without a snapshot and a pending outcome with it. -/
theorem Connection.afterError_failed (connection : Connection) (after : ResolveState) (counts : Counts)
    (position : Nat) {reason : ExecutionError} (other : reason ≠ .constraintRollback)
    (notFull : reason ≠ .databaseFull) (database : Database) :
    connection.afterError after counts (connection.state.failed position reason database) =
      { connection.afterWrite database counts with
        foreignKeys := after.foreignKeys, recursiveTriggers := after.recursiveTriggers } := by
  unfold SqlState.failed SqlState.finish
  cases snapshot : connection.state.snapshot <;>
    simp [Connection.afterError, Connection.afterWrite, snapshot, other, notFull]

end Belay.Sqlite.Model
