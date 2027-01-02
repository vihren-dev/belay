module

public import BelaySqliteDomain.Write.Run

public import BelaySqliteDomain.Catalog.Exec
public import Belay.Sqlite.Model.Query.Exec -- shake: keep (ADR 0036 D4)
public import BelaySqliteDomain.Resolution.Exec -- shake: keep (ADR 0036 D4)
public import BelaySqliteDomain.Values.Exec -- shake: keep (ADR 0036 D4)
import Belay.Sqlite.Model.Mutation.Exec -- shake: keep (Verso references to KeyState and KeyStop)

public section

set_option doc.verso true

/-! Outcomes distinguish successful execution, failure and an open transaction. -/

namespace Belay.Sqlite.Model

/-- The final database and transaction status. Use {lean}`Outcome.success`
for successful execution outside a transaction. -/
inductive Outcome where
  /-- Successful computation with its resulting database. The SQL executor uses
  a pending outcome when a transaction remains open. -/
  | success (database : Database)
  /-- A stopped statement at its zero-based position, with the resulting database. -/
  | failure (position : Nat) (reason : ExecutionError) (database : Database)
  /-- An open transaction's original storage, visible database and optional error. -/
  | pending (persisted visible : Database) (error : Option (Nat × ExecutionError))

/-- Read the resulting visible database from every outcome, including an open
transaction. A separate accessor reads committed storage. -/
def Outcome.database : Outcome → Database
  | .success database | .failure _ _ database => database
  | .pending _ visible _ => visible

/-- Read the committed database: an open transaction exposes its original snapshot;
otherwise this is the visible {name}`Outcome.database`. -/
def Outcome.persistedDatabase : Outcome → Database
  | .pending persisted _ _ => persisted
  | outcome => outcome.database

/-! The connection state of script-directed SQL execution: the visible database, the
snapshot of an open transaction, the clock assignment and the counters, the transitions of one
statement, and the one path that publishes a statement's effect (ADR 0013, D8). -/

/-- The current connection view, optional transaction snapshot, clock assignment and counters.
Supply a database and omit the snapshot for an idle connection. -/
structure SqlStateData (storage : Type) where
  /-- Current connection-visible storage. -/
  database : storage
  /-- Pre-BEGIN committed storage; omit it outside a transaction. -/
  snapshot : Option storage := none
  /-- The clock value of the statement at each zero-based position, in SQLite's Julian-day
  milliseconds; 0 at every position by default, for a script that reads no clock. -/
  clock : Nat → Int := fun _ => 0
  /-- The counters that {lit}`changes()`, {lit}`total_changes()` and {lit}`last_insert_rowid()`
  read ({name}`Counters`); unknown by default. A rollback restores the database and leaves
  them. -/
  counters : Counters := {}

/-- State for operations local to one database. For example, a local
constraint check receives only its owning database. -/
abbrev SqlState := SqlStateData Database

/-- Attach an open transaction to a terminal result. A success becomes pending
without an error; a failure becomes pending with its position/error. An existing
pending result is retained. With no snapshot, return the supplied outcome. -/
def SqlState.finish (state : SqlState) (outcome : Outcome) : Outcome :=
  match state.snapshot, outcome with
  | none, _ => outcome
  | some original, .success result => .pending original result none
  | some original, .failure index reason result => .pending original result (some (index, reason))
  | _, .pending .. => outcome

/-- SQLite aborts an open transaction on a ROLLBACK conflict or {lit}`SQLITE_FULL`,
including exhaustion of automatic keys. Report the failure on the original
snapshot in both cases. Otherwise use {name}`SqlState.finish`. -/
def SqlState.failed (state : SqlState) (position : Nat) (reason : ExecutionError) (database : Database) : Outcome :=
  if reason = .constraintRollback ∨ reason = .databaseFull then match state.snapshot with
    | some original => .failure position reason original
    | none => state.finish (.failure position reason database)
  else state.finish (.failure position reason database)

/-- One SQL transition either continues with a connection state or halts with an
{name}`Outcome`. Evaluate a supplied statement to obtain a transition. -/
inductive SqlTransition where
  /-- Continue with this updated connection state. -/
  | next (state : SqlState)
  /-- Stop with this error or terminal result. -/
  | halt (outcome : Outcome)

/-- The transition of a statement's effect at its position, the one path that publishes
the result of a statement (ADR 0013, D8): an effect that succeeds continues with its
database; an error halts with the database that its algorithm keeps: the database that a
FAIL failure reached ({lean}`ExecutionError.constraintFail`), which keeps the earlier rows,
the input database for every other error, and the snapshot for ROLLBACK in a transaction
({name}`SqlState.failed`). -/
def SqlState.publish (state : SqlState) (position : Nat) : Effect → SqlTransition
  | .ok database => .next { state with database }
  | .error (reason, reached) =>
    .halt (state.failed position reason (if reason = .constraintFail then reached else state.database))

/-! Agreement relates the current and saved catalogs of execution and resolution. -/

/-- A connection state agrees with a resolution state when the visible database has the
current catalog of the resolution, and an open transaction's snapshot has the saved
catalog: both are absent, or both are present with equal catalogs. -/
def SqlState.Agrees (sql : SqlState) (state : ResolveState) : Prop :=
  sql.database.catalog = state.catalog ∧ sql.snapshot.map (·.catalog) = state.saved

/-! This module applies statement counts to transitions that continue execution. -/

/-- The transition of a statement with the counts it gives the counters: a transition that
continues takes the counters after the counts ({name}`Counters.apply`); a halt stays. -/
def SqlTransition.counted (counts : Counts) : SqlTransition → SqlTransition
  | .next state => .next { state with counters := state.counters.apply counts }
  | .halt outcome => .halt outcome

/-! This module identifies whether a resolved statement reads the clock, based on the
clock-reading expressions it contains. -/

namespace Resolved

/-- Whether a statement reads the clock: it has an expression that reads it
({name}`Expr.readsClock`, {name}`Statement.clockExpressions`). The execution gives a
statement that does not the clock value 0, which it does not read ({lit}`runSqlAt`). -/
def Statement.readsClock (statement : Statement) : Bool :=
  statement.clockExpressions.any Expr.readsClock

end Resolved

/-! Diagnostics for missing clock assignments and unknown counter values. -/

/-- The reason of a statement that reads the clock in a run without a clock. -/
def clockUnmodeled : String :=
  "the statement reads the clock, which this run does not describe; write the time as a literal value"

/-- The reason of a statement that calls a counter function that the connection does not know
(ADR 0024, D2): it names the function and says how to make the value known. -/
def counterUnknownReason (kind : CounterKind) : String :=
  let function := match kind with
    | .changes => "changes()"
    | .totalChanges => "total_changes()"
    | .lastInsertRowid => "last_insert_rowid()"
  s!"the statement calls {function}, whose value on this connection the run does not know; start the run on a new connection"

end Belay.Sqlite.Model
