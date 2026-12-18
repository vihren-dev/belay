module

public import Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.Dispatch.ConnectionStep
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Outcome
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! How statement failure affects a connection with or without a transaction. -/

namespace Belay.Sqlite.Model

/-- For every connection, resolution state, counts, position, error other than
{lean}`ExecutionError.constraintRollback` and database: the connection after the failure of the statement with the
error and the database ({name}`SqlState.failed`) is the connection after the write of the database with the counts
({name}`Connection.afterWrite`), with the settings of the resolution state. In plain words, such a failure keeps
the snapshot of an open transaction and the clock assignment, stores the database, and applies the counts to the
counters of the connection. Proof sketch:
split on the snapshot; {name}`SqlState.finish` gives a failure without a snapshot and a pending outcome with it. -/
theorem Connection.afterError_failed (connection : Connection) (after : ResolveState) (counts : Counts)
    (position : Nat) {reason : ExecutionError} (other : reason ≠ .constraintRollback) (database : Database) :
    connection.afterError after counts (connection.state.failed position reason database) =
      { connection.afterWrite database counts with
        foreignKeys := after.foreignKeys, recursiveTriggers := after.recursiveTriggers } := by
  unfold SqlState.failed SqlState.finish
  cases snapshot : connection.state.snapshot <;>
    simp [Connection.afterError, Connection.afterWrite, snapshot, other]

end Belay.Sqlite.Model
