module

public import BelaySqliteDomain.Exec

public section

set_option doc.verso true

/-! A transaction saves the database. Its counters, settings and host clock position
belong to the connection or session and survive a rollback. -/

namespace BelaySqlite
open Belay.Sqlite.Model

/-- The state of one connection between statements. For a fresh connection, set
the counters to {name}`Counters.newConnection` and use the settings of the profile.
Omit the counters when their initial values are unknown. -/
structure Connection where
  /-- The visible database, including writes of the open transaction. -/
  database : Database
  /-- The database at BEGIN. Even an unchanged image marks an open transaction. -/
  snapshot : Option Database := none
  /-- Changes, total changes and the last inserted rowid, each with its knownness. -/
  counters : Counters := {}
  /-- Whether the connection enforces foreign keys. -/
  foreignKeys : Bool := false
  /-- Whether the connection runs recursive triggers. -/
  recursiveTriggers : Bool := false
  deriving Repr, DecidableEq

/-- The committed database. During a transaction, use {name}`Connection.database`
instead for queries on the same connection. -/
def Connection.persisted (c : Connection) : Database :=
  c.snapshot.getD c.database

/-- The catalogs and settings visible to resolution. For example, an open
transaction contributes a saved catalog even before its first write. -/
def Connection.resolveState (c : Connection) : ResolveState :=
  { catalog := c.database.catalog, saved := c.snapshot.map (·.catalog),
    foreignKeys := c.foreignKeys, recursiveTriggers := c.recursiveTriggers }

/-- A connection with its external input schedule. Omit the clock for a host
that supplies no time, and the index before the first statement. -/
structure Session where
  /-- The connection on which the next statement runs. -/
  connection : Connection
  /-- SQLite Julian-day milliseconds for each zero-based statement position. -/
  clock : Option (Nat → Int) := none
  /-- Number of replies delivered since index zero, including SQL errors. -/
  index : Nat := 0

/-- Deliver one reply and continue with its actual connection. For example,
after an error the clock advances even if no rows changed. -/
def Session.advance (s : Session) (next : Connection) : Session :=
  { s with index := s.index + 1, connection := next }

/-- The current time of a statement that reads it, or zero when no time is
needed. A missing required clock gives {lean}`(none : Option Int)`. -/
def Session.statementClock (s : Session) (statement : Resolved.Statement) : Option Int :=
  if statement.clockExpressions.any Resolved.Expr.readsClock then s.clock.map (· s.index)
  else some 0

/-- What the host observes after a statement. For example, a successful
transaction control command reports zero changes. -/
inductive Reply where
  /-- The rows in delivery order, including any RETURNING rows. -/
  | rows (values : List (List Value))
  /-- Completion without rows, with the direct change count. -/
  | done (changes : Nat)
  /-- Failure with the primary SQLite result code. -/
  | error (code : Nat)
  deriving Repr, DecidableEq

/-- The runtime failures specific to adding a generated column. For example,
a computed NULL can violate the new column's constraint. -/
inductive GeneratedFailure where
  /-- A STORED column would need to rewrite existing rows. -/
  | stored
  /-- The computed value of a required column is NULL. -/
  | notNull
  /-- The computed storage class is invalid in a STRICT table. -/
  | strictType
  /-- A CHECK of the added column fails. -/
  | check
  deriving Repr, DecidableEq

/-- A failure during evaluation. Errors with the same primary code can retain
different writes. For example, a FAIL conflict keeps earlier rows. -/
inductive RuntimeError where
  /-- A constraint aborts the statement. -/
  | constraintViolation
  /-- A FAIL conflict keeps changes before the violating row. -/
  | constraintFail
  /-- A ROLLBACK conflict cancels an open transaction. -/
  | constraintRollback
  /-- Exhaustion of automatic rowids rolls back the transaction. -/
  | databaseFull
  /-- Integer overflow in an aggregate. -/
  | integerOverflow
  /-- SQLite needs an integer, for example in LIMIT. -/
  | datatypeMismatch
  /-- A function fails, for example on malformed JSON. -/
  | functionError
  /-- A new NOT NULL column would contain NULL. -/
  | nullColumnDefault
  /-- A nonconstant default would require updating existing rows. -/
  | nonConstantColumnDefault
  /-- The default fails a CHECK of the new column. -/
  | checkColumnDefault
  /-- A generated ADD COLUMN failed before publishing the schema. -/
  | generatedColumn (failure : GeneratedFailure)
  /-- A REFERENCES column requires a NULL default on a populated table. -/
  | referenceColumnDefault
  deriving Repr, DecidableEq

/-- Primary SQLite error code delivered to the host. For example, all
constraint conflict algorithms report {lit}`SQLITE_CONSTRAINT` (19). -/
def RuntimeError.primaryCode : RuntimeError → Nat
  | .generatedColumn .strictType | .constraintViolation | .constraintFail | .constraintRollback => 19
  | .generatedColumn .stored | .generatedColumn .notNull | .generatedColumn .check => 1
  | .databaseFull => 13
  | .datatypeMismatch => 20
  | .integerOverflow | .functionError | .nullColumnDefault | .nonConstantColumnDefault
  | .checkColumnDefault | .referenceColumnDefault => 1

/-- One complete result before publication. Keep the image, reply data and counts
of the same execution together. For a read, supply the original database and
omit the counts. A write with RETURNING supplies its new image and counts. -/
inductive Effect where
  /-- Save the current database if idle. -/
  | begin
  /-- Close the transaction and keep the visible database. -/
  | commit
  /-- Restore the saved database and close the transaction. -/
  | rollback
  /-- Set a connection option, subject to the transaction boundary. -/
  | setting (setting : Syntax.PragmaSetting) (on : Bool)
  /-- Completion without rows. The direct changes determine the reply. -/
  | done (database : Database) (counts : Counts := {})
  /-- Deliver these rows with the database and counts of this execution. -/
  | rows (values : List (List Value)) (database : Database) (counts : Counts := {})
  /-- A failed execution reports the image it reached before conflict handling. -/
  | error (reason : RuntimeError) (reached : Database) (counts : Counts := {})

/-- Publish a statement image and apply its counter updates exactly once.
For example, the counts of a failed write can change the last inserted rowid. -/
def Connection.afterWrite (c : Connection) (database : Database) (counts : Counts) : Connection :=
  { c with database, counters := c.counters.apply counts }

/-- Publish one effect and its reply. A failed control command returns
{lit}`SQLITE_ERROR` (1) with the original connection. A failed write always
applies its counts. FAIL keeps earlier rows, ROLLBACK conflicts and
{lit}`SQLITE_FULL` restore committed storage, and other errors undo the statement. -/
def Connection.publish (c : Connection) : Effect → Reply × Connection
  | .begin => match c.snapshot with
    | some _ => (.error 1, c)
    | none => (.done 0, { c with snapshot := some c.database })
  | .commit => match c.snapshot with
    | none => (.error 1, c)
    | some _ => (.done 0, { c with snapshot := none })
  | .rollback => match c.snapshot with
    | none => (.error 1, c)
    | some original => (.done 0, { c with database := original, snapshot := none })
  | .setting .foreignKeys on =>
    (.done 0, { c with foreignKeys := if c.snapshot.isSome then c.foreignKeys else on })
  | .setting .recursiveTriggers on => (.done 0, { c with recursiveTriggers := on })
  | .done db counts => (.done (counts.changes.getD 0), c.afterWrite db counts)
  | .rows rows db counts => (.rows rows, c.afterWrite db counts)
  | .error reason reached counts =>
    let next := if reason = .constraintRollback ∨ reason = .databaseFull then
        { c with database := c.persisted, snapshot := none }
      else if reason = .constraintFail then { c with database := reached }
      else c
    (.error reason.primaryCode, { next with counters := c.counters.apply counts })

end BelaySqlite
