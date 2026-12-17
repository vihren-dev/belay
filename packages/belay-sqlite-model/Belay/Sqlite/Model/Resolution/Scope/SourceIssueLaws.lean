module

public import Belay.Sqlite.Model.Resolution.Scope.SourceIssue
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Scope.SourceIssue

public section

set_option doc.verso true

/-! Moving a source issue to a child node preserves the original error. -/

namespace Belay.Sqlite.Model

/-- For every path and issue: moving a source issue below a node is {name}`SourceIssue.under`. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.underable_sourceIssue (path : List Nat) (issue : SourceIssue) :
    Traced.Underable.under path issue = issue.under path := by rfl

/-- For every path: moving a source issue below a node is {name}`SourceIssue.under`, as a function. Proof sketch: both sides are equal by definition. -/
@[traced_drop] theorem Traced.underable_sourceIssue_function (path : List Nat) :
    (Traced.Underable.under path : SourceIssue → SourceIssue) = SourceIssue.under path := by rfl

end Belay.Sqlite.Model
