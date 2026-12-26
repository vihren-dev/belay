module

public import Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
public import Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.Dispatch.KeysUniqueWriteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The target table position of a plain write: a resolved INSERT, UPDATE or DELETE without rules for
triggers and foreign keys. Any other statement, including a write with rules, has none. For example, a
write with a trigger can change a second table, so it has no plain target. -/
def Resolved.Statement.plainWriteTarget : Resolved.Statement → Option Nat
  | .insert target _ _ _ none | .update target _ _ _ _ none | .delete target _ _ _ none => some target
  | .insert _ _ _ _ (some _) | .update _ _ _ _ _ (some _) | .delete _ _ _ _ (some _) => none
  | .createView .. | .createTableAs .. | .createTable .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .drop .. | .begin
  | .commit | .rollback | .insertSelect .. | .upsert .. | .prepareError _ | .query .. | .setting .. => none

/-- For every database, target, keys, table, supplied rows and result table: a failed write of the
result gives an error that keeps the input database and has the reason
{name}`ExecutionError.constraintViolation` or {name}`ExecutionError.datatypeMismatch`. Proof sketch:
unfold {name}`insertOutcome` and {name}`checkedWrite`; every failing branch states its reason. -/
theorem insertOutcome_error {database : Database} {target : Nat} {keys : List UniqueKey}
    {table : Table} {rows : List (List Value)} {result : Table} {reason : ExecutionError} {reached : Database}
    (failed : insertOutcome database target keys table rows result = .error (reason, reached)) :
    reached = database ∧ (reason = .constraintViolation ∨ reason = .datatypeMismatch) := by
  unfold insertOutcome at failed
  split at failed
  · dsimp only at failed
    split at failed <;> cases failed <;> simp
  · unfold checkedWrite at failed
    split at failed
    · cases failed
    · cases failed; simp

/-- For every database, target, keys and result table: a failed checked write keeps the input database
and has the reason {name}`ExecutionError.constraintViolation`. Proof sketch: unfold
{name}`checkedWrite`. -/
theorem checkedWrite_error {database : Database} {target : Nat} {keys : List UniqueKey} {result : Table}
    {reason : ExecutionError} {reached : Database}
    (failed : checkedWrite database target keys result = .error (reason, reached)) :
    reached = database ∧ reason = .constraintViolation := by
  unfold checkedWrite at failed
  split at failed
  · cases failed
  · cases failed; simp

/-- For every successful {name}`updateOutcome`, the database after the write stores the result rows
at the target. Proof sketch: success excludes the mismatch and constraint branches. -/
theorem updateOutcome_ok {database written : Database} {target keys context table assignments filter result}
    (success : updateOutcome database target keys context table assignments filter result = .ok written) :
    written = database.setRows target result.rows := by
  unfold updateOutcome checkedWrite at success
  split at success
  · cases success
  · split at success <;> cases success; rfl

/-- For every failed {name}`updateOutcome`, the reached database is the input and the reason is
a datatype mismatch or a constraint violation. Proof sketch: split the mismatch check and use
{name}`checkedWrite_error` for the remaining case. -/
theorem updateOutcome_error {database reached : Database} {target keys context table assignments filter result reason}
    (failed : updateOutcome database target keys context table assignments filter result = .error (reason, reached)) :
    reached = database ∧ (reason = .datatypeMismatch ∨ reason = .constraintViolation) := by
  unfold updateOutcome at failed
  split at failed
  · cases failed; simp
  · obtain ⟨rfl, rfl⟩ := checkedWrite_error failed
    exact ⟨rfl, Or.inr rfl⟩

/-- What a plain write to another table, or a read, cannot change at a position: the catalog, the table
at the position with its rows, the snapshot of an open transaction, and the two connection settings. The
counters are not in it, because every write and some reads change them. -/
def Connection.shelter (position : Nat) (connection : Connection) :
    Catalog × Option Table × Option Model.Database × Bool × Bool :=
  (connection.state.database.catalog, connection.state.database.table position, connection.state.snapshot,
    connection.foreignKeys, connection.recursiveTriggers)

/-- For every position and two connections with the same shelter: both connections give the same state of
resolution. Proof sketch: the state of resolution is made of the catalog, the catalog of the snapshot and the
two settings, which the shelter holds. -/
theorem Connection.shelter_resolveState {position : Nat} {connection other : Connection}
    (same : connection.shelter position = other.shelter position) :
    connection.resolveState = other.resolveState := by
  simp only [Connection.shelter, Prod.mk.injEq] at same
  obtain ⟨catalog, -, snapshot, foreignKeys, recursiveTriggers⟩ := same
  simp [Connection.resolveState, catalog, snapshot, foreignKeys, recursiveTriggers]

/-- A resolved statement that leaves the shelter of a position unchanged: a plain write to a table other than
the table at the position, or a query, or a statement that SQLite refuses with a prepare error. For example,
an INSERT into another table is sheltered from position 0 when its table is not at position 0. -/
def Resolved.Statement.ShelteredFrom (position : Nat) (statement : Resolved.Statement) : Prop :=
  (∃ target, statement.plainWriteTarget = some target ∧ target ≠ position) ∨
    (∃ query subqueries, statement = .query query subqueries) ∨ ∃ error, statement = .prepareError error

end Belay.Sqlite.Model
