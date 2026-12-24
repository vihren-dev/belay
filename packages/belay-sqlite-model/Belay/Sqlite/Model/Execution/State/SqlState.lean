module

public import Belay.Sqlite.Model.Catalog.Exec
public import Belay.Sqlite.Model.Query.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Values.Exec -- shake: keep (ADR 0036 D4)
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

/-- What one statement does to the database, without its position (ADR 0006): the
database after it, or the error with the database that the statement reached, which
the script decides to keep or not ({lit}`SqlState.publish`). For example, a FAIL failure
of an INSERT reaches the database with its earlier rows. -/
abbrev Effect := Except (ExecutionError × Database) Database

/-- The database of an effect: the database after it, or the database that its error
reached. -/
def effectDatabase : Effect → Database
  | .ok database => database
  | .error (_, database) => database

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

/-! This module records the effect, written rows and counter changes of row-by-row writes. -/

/-- What a write that runs row by row gives: its effect, the rows that it wrote
({name}`KeyState.written`), what it does to the counters of the connection, and whether the model
describes it on the database. -/
structure KeyRun where
  /-- The effect of the write. -/
  effect : Effect
  /-- The rows that the statement wrote, for its {lit}`RETURNING` rows. -/
  written : List Row
  /-- What the write does to the counters of the connection ({name}`Counts`). -/
  counts : Counts := {}
  /-- Whether the model describes the write: its rows are described ({name}`KeyStop.undescribed`
  does not occur), no subquery reads a table while an action or a trigger changes the tables,
  every table that an action or a trigger changed satisfies its constraints before the write,
  and every changed table has bounded rowids. -/
  ready : Bool
  /-- Companion images after nested writes. The local effect supplies the focused image. -/
  images : Option (Schemas Database) := none

/-! A statement run records its effect, counter changes and alternative executions. -/

/-- A further possible execution of a statement, beside the execution that the model's own
traversal takes (ADR 0019, D4, amended 2026-10-25). An index can change rowids, partial writes and
the precedence of errors, so one statement can have several admitted results. Each one is complete:
it has its own effect, its own counts for the counters of the connection and its own rows
of a write that checks foreign keys. Two executions are never merged field by field. -/
structure StatementRun.Alternative where
  /-- The effect of this execution ({lit}`StatementRun.effect`). -/
  effect : Effect
  /-- What this execution does to the counters of the connection ({lit}`StatementRun.counts`). -/
  counts : Counts := {}
  /-- The rows that this execution wrote, when it checks foreign keys ({lit}`StatementRun.keyRows`). -/
  keyRows : Option (List Row) := none
  /-- Companion images after nested writes. The local effect supplies the focused image. -/
  images : Option (Schemas Database) := none

/-- What running one statement on a database gives: its effect, whether the model
describes it on the database (the support check), what it does to the counters of its
connection, and for a write that checks foreign keys the rows that it wrote. All read the same
computation of the write or the query (ADR 0024, D2). These fields describe the execution that the
model's own traversal takes; {lit}`alternatives` lists the other admitted executions. -/
structure StatementRun where
  /-- The effect of the statement ({lit}`literalStep`). -/
  effect : Effect
  /-- Whether the model describes the statement on the database ({lit}`statementReady`). -/
  ready : Bool
  /-- What the statement does to the counters of the connection, for a success and for a failure
  ({name}`Counts`); the default leaves all three, as every statement except a write does. -/
  counts : Counts := {}
  /-- The rows that a write that checks foreign keys wrote ({name}`KeyRun.written`); none for
  every other statement. -/
  keyRows : Option (List Row) := none
  /-- The other admitted executions of the statement, each with its own effect and counts; none for
  every statement that the model describes with one next state. The support check
  ({lit}`ready`) covers the statement and all its executions. -/
  alternatives : List StatementRun.Alternative := []
  /-- Companion images after nested writes. The local effect supplies the focused image. -/
  images : Option (Schemas Database) := none

/-- The run of an alternative execution as a run of its own, for the functions that read one run
({name}`StatementRun`). Its support check is true, because {lit}`ready` of the statement's run covers every
execution. -/
def StatementRun.Alternative.toRun (alternative : StatementRun.Alternative) : StatementRun :=
  { effect := alternative.effect, ready := true, counts := alternative.counts, keyRows := alternative.keyRows,
    images := alternative.images }

/-- Whether an effect is no error with the reason {name}`ExecutionError.unmodeled`. An execution with
such an effect has no output ({lit}`Output.ofStep`), and a step that has one ends the run. -/
def Effect.isModeled : Effect → Bool
  | .ok _ => true
  | .error (reason, _) => reason != .unmodeled

/-- The effects of all admitted executions of a run: its own, then those of its alternatives. A law
about every admitted execution of a statement reads this list. -/
def StatementRun.effects (run : StatementRun) : List Effect :=
  run.effect :: run.alternatives.map (·.effect)

/-- The run of a write whose plain computation gives the effect, the support check and the
counts: the same with foreign keys off, and with them on the run of the keys
({name}`KeyRun`), described when both are. -/
def StatementRun.withKeys (effect : Effect) (ready : Bool) (counts : Counts) : Option KeyRun → StatementRun
  | none => { effect, ready, counts }
  | some run => { effect := run.effect, ready := ready && run.ready, counts := run.counts, keyRows := some run.written,
                  images := run.images }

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
