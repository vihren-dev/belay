import SqliteMigration.WritePublish
import SqliteMigration.WriteInvariants

set_option doc.verso true

/-! Lift the run comparison to the checked, single-connection entry point. -/

namespace SqliteMigration.WriteStep
open Belay.Sqlite.Model BelaySqlite BelayFoundations.Exec

/-- Dispatch sends every schema or literal write to its local computation,
including statements with triggers and foreign keys. Proof sketch: split
on the resolved constructor to exclude reads and controls. -/
private theorem local_dispatch (f : Frame) (scope : WriteRun.localStatement f.handle.bound = true) :
    dispatch Write.evaluate f =
      Write.emit ⟨0, f.index, 0, 0, 0, 0⟩ (Write.localChange f.now
        (f.connection.counters.view f.handle.bound.counterReads)
        f.values f.connection.database f.handle.bound) := by
  unfold dispatch Write.evaluate
  cases h : f.handle.bound <;> simp [WriteRun.localStatement, h] at scope ⊢

/-- For every well-bound prepared local write with its clock and counters,
the checked program emits the reference run and attaches the replacement
RETURNING projection. This covers errors and gaps. It compares the
storage run. The RETURNING expressions require a separate comparison.
Proof sketch: eliminate
the preparation and clock checks, then replace only the storage component
by the run from {name}`WriteRun.local_run`. -/
theorem checked (profile : Profile) (s : Session) (request : Request)
    (p : Prepared) (width : Nat) (now : Int)
    (prepared : prepare ⟨profile, .execution⟩ s.connection.resolveState request.written = .ready p)
    (scope : WriteRun.localStatement p.bound = true)
    (slots : parameterWidth p.written = some width)
    (within : width ≤ p.context.profile.limits.variableNumber)
    (fits : request.values.length ≤ width)
    (supported : ∀ v ∈ request.values, bindingSupported p.context.profile.limits v = true)
    (clock : s.statementClock p.bound = some now)
    (known : s.connection.counters.firstUnknown p.bound.counterReads = none) :
    let db := s.connection.database
    let counts := s.connection.counters.view p.bound.counterReads
    let rows := (Write.localChange now counts request.values db p.bound).rows
    BelaySqlite.step profile request s Write.evaluate =
      (Write.emit ⟨0, s.index, 0, 0, 0, 0⟩
        ⟨runStatement now counts request.values p.bound db, rows⟩).bind fun effect =>
        .ret (deliver s p effect) := by
  rw [BelaySqlite.step, Request.dispatch request profile _ _ _ p prepared width slots within fits supported]
  simp only [BelaySqlite.execute, clock, known]
  rw [local_dispatch _ scope, ← WriteRun.local_run _ _ _ _ _ scope]

/-- On a translated error, publication both reports the reference code
and advances to the reference successor. The connection supplied for
comparison must project to the same live state. Proof sketch: evaluate
the driver on the error and substitute the conflict-policy comparison. -/
theorem failed (s : Session) (p : Prepared) (c : Belay.Sqlite.Model.Connection)
    (same : s.connection = WritePublish.project c) (db : Database) (counts : Counts)
    (reason : ExecutionError) (failure : RuntimeError) (translated : Write.failure reason = some failure) :
    deliver s p (.error failure db counts) =
      (⟨.error reason.primaryCode, .executed p (some failure)⟩,
       s.advance (WritePublish.successor c s.index (.error (reason, db)) counts)) := by
  simp only [deliver, same, WritePublish.error c s.index reason failure db counts translated]

end SqliteMigration.WriteStep
