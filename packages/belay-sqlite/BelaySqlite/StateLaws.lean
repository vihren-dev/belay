module

public import BelaySqlite.State
import all BelaySqlite.State
import BelaySqliteDomain

public section

set_option doc.verso true

/-! Exact publication rules for a single execution. The equations give both
the reply and the connection available to the next statement. -/

namespace BelaySqlite
open Belay.Sqlite.Model

/-- For every session and successor connection, {name}`Session.advance`
uses that connection, keeps the clock and increments the index once.
Proof sketch: expand the session update. -/
theorem Session.advance_eq (s : Session) (next : Connection) :
    s.advance next = { s with index := s.index + 1, connection := next } := by rfl

/-- For every session and resolved statement, a clock read gets the scheduled
value at the current index, or no value if there is no clock. A statement
without a clock read always gets zero. Proof sketch: unfold the read guard. -/
theorem Session.statementClock_eq (s : Session) (statement : Resolved.Statement) :
    s.statementClock statement =
      if statement.clockExpressions.any Resolved.Expr.readsClock then s.clock.map (· s.index)
      else some 0 := by rfl

/-- For every session and statement, a missing clock value means exactly that
the statement reads the clock and the session has none.
Proof sketch: split on demand and the optional schedule. -/
theorem Session.statementClock_none_iff (s : Session) (statement : Resolved.Statement) :
    s.statementClock statement = none ↔
      statement.clockExpressions.any Resolved.Expr.readsClock = true ∧ s.clock = none := by
  rw [statementClock_eq]
  split <;> simp_all

/-- For every runtime error, a constraint conflict or STRICT type failure
gives primary code 19, full storage gives 13 and a datatype mismatch gives 20.
All other cases give 1. Proof sketch: inspect the error and any generated
column failure. -/
theorem RuntimeError.primaryCode_eq (reason : RuntimeError) :
    reason.primaryCode =
      match reason with
      | .constraintViolation | .constraintFail | .constraintRollback | .generatedColumn .strictType => 19
      | .databaseFull => 13
      | .datatypeMismatch => 20
      | .integerOverflow | .functionError | .nullColumnDefault | .nonConstantColumnDefault
      | .checkColumnDefault | .referenceColumnDefault | .generatedColumn .stored
      | .generatedColumn .notNull | .generatedColumn .check => 1 := by
  cases reason with
  | generatedColumn failure => cases failure <;> rfl
  | _ => rfl

namespace Connection

/-- For each connection, resolution sees the visible catalog, the saved
catalog exactly when a transaction is open, and both current settings.
Proof sketch: project the database images. -/
theorem resolveState_eq (c : Connection) :
    c.resolveState =
      { catalog := c.database.catalog, saved := c.snapshot.map (·.catalog),
        foreignKeys := c.foreignKeys, recursiveTriggers := c.recursiveTriggers } := by rfl

/-- Every connection exposes its saved database as committed storage when
a transaction is open and its visible database otherwise.
Proof sketch: read the optional snapshot. -/
theorem persisted_eq (c : Connection) :
    c.persisted = c.snapshot.getD c.database := by rfl

/-- For every connection, BEGIN saves the visible database when idle and
reports zero changes. With an open transaction it reports error 1 and
keeps the entire connection. Proof sketch: inspect the snapshot. -/
theorem publish_begin (c : Connection) :
    c.publish .begin =
      match c.snapshot with
      | none => (.done 0, { c with snapshot := some c.database })
      | some _ => (.error 1, c) := by
  cases h : c.snapshot <;> simp [publish, h]

/-- For every connection, COMMIT closes an open transaction without changing
the visible database and reports zero changes. When idle it reports error 1
with the same connection. Proof sketch: inspect the snapshot. -/
theorem publish_commit (c : Connection) :
    c.publish .commit =
      match c.snapshot with
      | none => (.error 1, c)
      | some _ => (.done 0, { c with snapshot := none }) := by
  cases h : c.snapshot <;> simp [publish, h]

/-- For every connection, ROLLBACK closes an open transaction, restores
the saved database and reports zero changes. When idle it reports error 1.
Both cases keep the counters and settings. Proof sketch: inspect the snapshot. -/
theorem publish_rollback (c : Connection) :
    c.publish .rollback =
      match c.snapshot with
      | none => (.error 1, c)
      | some db => (.done 0, { c with database := db, snapshot := none }) := by
  cases h : c.snapshot <;> simp [publish, h]

/-- For either requested value, every connection changes only foreign key
enforcement when idle, ignores the request in a transaction and reports
zero changes. Proof sketch: expand the transaction guard. -/
theorem publish_foreignKeys (c : Connection) (on : Bool) :
    c.publish (.setting .foreignKeys on) =
      (.done 0, { c with foreignKeys := if c.snapshot.isSome then c.foreignKeys else on }) := by rfl

/-- For either requested value and every connection, the recursive trigger
setting takes that value even in a transaction. The reply reports zero changes
and all other fields stay the same. Proof sketch: unfold the setting update. -/
theorem publish_recursiveTriggers (c : Connection) (on : Bool) :
    c.publish (.setting .recursiveTriggers on) =
      (.done 0, { c with recursiveTriggers := on }) := by rfl

/-- For every connection, image and counts, a completion without rows reports
the given direct changes or zero if absent. It installs the image, applies the
counts and keeps the snapshot and settings. Proof sketch: unfold publication. -/
theorem publish_done (c : Connection) (db : Database) (counts : Counts) :
    c.publish (.done db counts) =
      (.done (counts.changes.getD 0), { c with database := db, counters := c.counters.apply counts }) := by rfl

/-- For every connection, row list, image and counts, a row response preserves
the exact list, installs the image and applies the counts. It keeps the snapshot
and settings. Proof sketch: unfold publication. -/
theorem publish_rows (c : Connection) (rows : List (List Value)) (db : Database) (counts : Counts) :
    c.publish (.rows rows db counts) =
      (.rows rows, { c with database := db, counters := c.counters.apply counts }) := by rfl

/-- For every connection, returning rows with its own image and no updates
leaves it unchanged. Proof sketch: {name}`publish_rows` with
{name}`Counters.apply_default`. -/
theorem publish_read (c : Connection) (rows : List (List Value)) :
    c.publish (.rows rows c.database) = (.rows rows, c) := by
  simp [publish_rows, Counters.apply_default]

/-- For every connection, error, reached image and counts, the reply carries
the error's primary code and the successor applies the counts. ROLLBACK
conflicts and full storage restore the committed database and clear the
snapshot. FAIL keeps the reached image. All remaining failures keep the input
image. Except for transaction cancellation the snapshot stays unchanged.
Proof sketch: inspect each error and reduce its publication decisions. -/
theorem publish_error (c : Connection) (reason : RuntimeError) (reached : Database) (counts : Counts) :
    c.publish (.error reason reached counts) =
      (.error reason.primaryCode,
       if reason = .constraintRollback ∨ reason = .databaseFull then
         { c with database := c.persisted, snapshot := none, counters := c.counters.apply counts }
       else { c with database := if reason = .constraintFail then reached else c.database,
                     counters := c.counters.apply counts }) := by
  cases reason <;> rfl

/-- For every connection and effect, both successful and failed evaluations
apply exactly their own counts. Control commands and settings keep all counters.
Proof sketch: inspect the effect, splitting transaction controls on the snapshot. -/
theorem publish_counters (c : Connection) (effect : Effect) :
    (c.publish effect).2.counters =
      match effect with
      | .done _ counts | .rows _ _ counts | .error _ _ counts => c.counters.apply counts
      | .begin | .commit | .rollback | .setting .. => c.counters := by
  cases effect with
  | begin | commit | rollback => cases h : c.snapshot <;> simp [publish, h]
  | setting kind _ => cases kind <;> rfl
  | done | rows | error => rfl

/-- For any idle connection, publishing a write between BEGIN and ROLLBACK
restores the original database and idle state but preserves the write's counter
updates. This holds for every resulting image and every choice of counts.
Proof sketch: apply the three publication equations to the successive states. -/
theorem rollback_after_write (c : Connection) (idle : c.snapshot = none) (db : Database) (counts : Counts) :
    (((c.publish .begin).2.publish (.done db counts)).2.publish .rollback) =
      (.done 0, { c with counters := c.counters.apply counts }) := by
  cases c
  simp_all [publish_begin, publish_done, publish_rollback]

end Connection
end BelaySqlite
