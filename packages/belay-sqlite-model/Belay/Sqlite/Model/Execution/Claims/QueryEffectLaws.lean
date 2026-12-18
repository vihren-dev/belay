module

import Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
public import Belay.Sqlite.Model.Execution.Dispatch.Step
public import Belay.Sqlite.Model.Query.Exec
import all Belay.Sqlite.Model.Execution.Dispatch.Step
import all Belay.Sqlite.Model.Execution.State.Outcome

public section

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
  unfold queryEffect
  rw [QueryRun.error_eq]
  cases m : run.mismatch <;> cases o : run.overflow <;> cases f : run.fault <;> simp [m, o, f]

end Belay.Sqlite.Model.Resolved
