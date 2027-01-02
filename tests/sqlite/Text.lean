import Belay
import BelaySqlite.Exec

/-! Check the syntax produced by the public SQL frontend against every cleanup
request. The kernel checks the elaborated terms. The parser runs at elaboration. -/

namespace SqliteMigration.Text
open Belay.Sqlite BelaySqlite.Cleanup

/-- Use the public database literal to describe the initial empty table. -/
def sessions : Database := db! "CREATE TABLE sessions(revoked_at INTEGER);"

/-- The literal gives exactly the cleanup database. Proof by reduction of the
elaborated database and the single-table constructor. -/
theorem schema_exact : sessions.raw = database [] := rfl

/-- Installing the input rows preserves their order, physical rowids and cells.
Proof by reducing the replacement of the only table's rows. -/
theorem seed_exact (rows : List Model.Row) :
    sessions.raw.setRows 0 rows = database rows := rfl

/-- Translate each statement separately so the caller can branch after each reply.
True selects revoked sessions and false selects active sessions. -/
def script : Bool → Command → Script
  | _, .start => sql "BEGIN;"
  | _, .save => sql "COMMIT;"
  | _, .undo => sql "ROLLBACK;"
  | true, .count => sql "SELECT count(*) FROM sessions WHERE revoked_at IS NOT NULL;"
  | false, .count => sql "SELECT count(*) FROM sessions WHERE revoked_at IS NULL;"
  | true, .purge => sql "DELETE FROM sessions WHERE revoked_at IS NOT NULL;"
  | false, .purge => sql "DELETE FROM sessions WHERE revoked_at IS NULL;"

/-- Each translation gives one statement and no bindings, exactly as requested.
Proof by reducing the syntax of every command for each polarity. -/
theorem request_exact (b : Bool) (cmd : Command) :
    (script b cmd).statements = [((request b cmd).written, [])] ∧
      (request b cmd).values = [] := by
  cases b <;> cases cmd <;> exact ⟨rfl, rfl⟩

end SqliteMigration.Text
