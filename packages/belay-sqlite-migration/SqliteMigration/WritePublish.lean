import SqliteMigration.WriteRun

set_option doc.verso true

/-! Compare both connection images and all counters on the same write.
These statements do not change connection settings. -/

namespace SqliteMigration.WritePublish
open Belay.Sqlite.Model
open BelaySqlite (RuntimeError)

/-- Project the reference connection without its unused internal clock. -/
def project (c : Connection) : BelaySqlite.Connection :=
  ⟨c.state.database, c.state.snapshot, c.state.counters, c.foreignKeys, c.recursiveTriggers⟩

/-- Publish one reference write at its statement index. Use the existing
settings since neither DDL nor DML modifies the two connection pragmas. -/
def successor (c : Connection) (index : Nat) (effect : Effect) (counts : Counts) :
    BelaySqlite.Connection :=
  project (c.afterStep c.resolveState counts ((c.state.publish index effect).counted counts))

/-- For every successful image and count update, a completion agrees
with the reference successor and reports the direct change count, or
zero if absent. Proof sketch: evaluate both publication functions. -/
theorem done (c : Connection) (i : Nat) (db : Database) (counts : Counts) :
    (project c).publish (.done db counts) =
      (.done (counts.changes.getD 0), successor c i (.ok db) counts) := by rfl

/-- Every delivered row list for a successful write has the reference
successor. This does not establish that the rows are permitted.
Proof sketch: publication applies the same counter update as completion. -/
theorem rows (c : Connection) (i : Nat) (db : Database) (counts : Counts)
    (ys : List (List Value)) :
    (project c).publish (.rows ys db counts) =
      (.rows ys, successor c i (.ok db) counts) := by rfl

/-- Every translated error has the reference result code, visible image,
saved image, settings and counters. This applies both inside and outside
a transaction and includes FAIL, ROLLBACK and automatic key exhaustion.
Proof sketch: split on the error and the saved image, then reduce the
two independent rollback policies. -/
theorem error (c : Connection) (i : Nat) (cause : ExecutionError) (failure : RuntimeError)
    (db : Database) (counts : Counts) (translated : BelaySqlite.Write.failure cause = some failure) :
    (project c).publish (.error failure db counts) =
      (.error cause.primaryCode, successor c i (.error (cause, db)) counts) := by
  rcases c with ⟨⟨image, saved, clock, counters⟩, fk, recursive⟩
  cases cause <;> try contradiction
  all_goals try rename_i reason; cases reason
  all_goals cases translated <;> cases saved <;> rfl

end SqliteMigration.WritePublish
