module

import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Select.SourceStage
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Select.SourceStage

public section

set_option doc.verso true

/-! A traced source stage preserves the result of the write. -/

namespace Belay.Sqlite.Model

/-- For every stage and continuation: the projection of a source stage is the choice on the projection
of the stage, as the write resolvers had it before the trace. Proof sketch: split on the result of the
stage; both sides are equal by definition. -/
@[traced_drop] theorem Traced.drop_sourceStage (catalog : Catalog) (step : Traced SourceIssue α)
    (next : α → TracedResolution) :
    (Traced.sourceStage catalog step next).drop = match step.drop with
      | .error (.noSuchTable name) => prepareError catalog (.noSuchTable name)
      | .error (.value issue) => issueResolution catalog [] issue
      | .ok value => (next value).drop := by
  unfold Traced.sourceStage
  cases step.drop with
  | ok _ => rfl
  | error issue => cases issue <;> rfl

end Belay.Sqlite.Model
