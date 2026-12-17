module

public import Belay.Sqlite.Model.Resolution.Select.ExprForms
public import Belay.Sqlite.Model.Resolution.Scope.TracedIssues
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Scope.TracedIssues
import all Belay.Sqlite.Model.Resolution.Select.ExprForms

public section

set_option doc.verso true

/-! Recording names preserves expression errors and the meaning of conditions. -/

namespace Belay.Sqlite.Model

/-- For every path and issue: moving an issue below a node is {name}`ValueIssue.under`. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.underable_valueIssue (path : List Nat) (issue : ValueIssue) :
    Traced.Underable.under path issue = issue.under path := by rfl

/-- For every path: moving an issue below a node is {name}`ValueIssue.under`, as a function. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.underable_valueIssue_function (path : List Nat) :
    (Traced.Underable.under path : ValueIssue → ValueIssue) = ValueIssue.under path := by rfl

/-- For every path and operand computation: the projection of {name}`Traced.condition` is
{name}`condition` of the projection. Proof sketch: unfold the definitions, push the projection through the monad with {lit}`traced_drop`, and split on the cases of the arm. -/
@[traced_drop] theorem Traced.drop_condition (path : List Nat) (operand : Traced ValueIssue Operand) :
    (Traced.condition path operand).drop = Belay.Sqlite.Model.condition path operand.drop := by
  unfold Traced.condition
  simp only [Traced.drop_map, Traced.drop_under]
  cases operand.drop <;> rfl

end Belay.Sqlite.Model
