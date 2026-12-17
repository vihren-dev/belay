module

import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Write.WriteStages
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Write.WriteStages

public section

set_option doc.verso true

/-! Dropping a write trace preserves both the chosen target and any error. -/

namespace Belay.Sqlite.Model

/-- For every stage and continuation: the projection of a stage is the choice on the projection of
the stage, as the write resolvers had it before the trace. Proof sketch: split on the result of the
stage; both sides are equal by definition. -/
@[traced_drop] theorem Traced.drop_stage (catalog : Catalog) (path : List Nat) (step : Traced ValueIssue α)
    (next : α → TracedResolution) :
    (Traced.stage catalog path step next).drop = match step.drop with
      | .error issue => issueResolution catalog path issue
      | .ok value => (next value).drop := by
  unfold Traced.stage
  cases step.drop <;> rfl

/-- For every lookup: the projection of a lookup is the choice on the catalog, as the write
resolvers had it before the trace. Proof sketch: split on the lookup; both sides are equal by definition. -/
@[traced_drop] theorem Traced.drop_withTarget (catalog : Catalog) (table : Identifier) (refusesSystem : Bool)
    (viewCase missingCase : TracedResolution) (found : Nat → CatalogTable → TracedResolution) :
    (Traced.withTarget catalog table refusesSystem viewCase missingCase found).drop =
      match catalog.findTable table with
      | some (position, entry) => (found position entry).drop
      | none => if (catalog.findView table).isSome then viewCase.drop else missingCase.drop := by
  unfold Traced.withTarget
  dsimp only
  cases catalog.findTable table with
  | some pair => cases pair <;> rfl
  | none => cases (catalog.findView table).isSome <;> rfl

end Belay.Sqlite.Model
