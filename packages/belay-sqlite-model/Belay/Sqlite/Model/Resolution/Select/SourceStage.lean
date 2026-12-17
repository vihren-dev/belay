module

import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.NameTraceTypes
public import Belay.Sqlite.Model.Resolution.Scope.Resolved
public import Belay.Sqlite.Model.Resolution.Scope.SourceIssue
public import Belay.Sqlite.Model.Resolution.Scope.StatementPrepareError
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Scope.ValueIssue
public import Belay.Sqlite.Model.Resolution.Write.WriteStages
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The stage of a write that reads the sources of its subqueries, with the name trace. -/

namespace Belay.Sqlite.Model

/-- Run a stage of a write that fails with a source issue, then the stage that its value selects. A
missing table or a prepare error ends the resolution as a prepare error that keeps the catalog, and a
restriction as a model restriction. The paths of the occurrences and of the restrictions of the stage are
those of the statement already. -/
def Traced.sourceStage (catalog : Catalog) (step : Traced SourceIssue α) (next : α → TracedResolution) :
    TracedResolution :=
  match step.drop with
  | .error (.noSuchTable name) => ⟨prepareError catalog (.noSuchTable name), step.trace⟩
  | .error (.value issue) => ⟨issueResolution catalog [] issue, step.trace⟩
  | .ok value => ⟨(next value).drop, step.trace ++ (next value).trace⟩

end Belay.Sqlite.Model
