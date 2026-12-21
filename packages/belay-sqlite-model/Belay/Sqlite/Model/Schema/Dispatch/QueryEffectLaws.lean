import Belay.Sqlite.Model.Schema.Dispatch.Execution
import Belay.Sqlite.Model.Query.Exec

set_option doc.verso true

/-! The statement effect reports the error of the query run. -/

namespace Belay.Sqlite.Model.Resolved

/-- For each database, source rows and run: the effect of the query ({name}`queryEffect`) is the
error of the run ({name}`QueryRun.error`) with the database, or the database when the run has no
error. So the readiness laws, which speak of {name}`QueryRun.error`, speak of the error that the
statement gives. Proof sketch: both definitions test the same flags in the same order. -/
theorem queryEffect_eq_error (database : Database) (source : SourceRows) (run : QueryRun) :
    queryEffect database (some (source, run)) =
      match run.error with
      | some error => .error (error, database)
      | none => .ok database := by
  unfold queryEffect QueryRun.error
  cases m : run.mismatch <;> cases o : run.overflow <;> cases f : run.fault <;> simp [m, o, f]

end Belay.Sqlite.Model.Resolved
