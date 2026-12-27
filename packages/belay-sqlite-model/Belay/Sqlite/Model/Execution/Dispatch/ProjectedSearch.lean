module

public import Belay.Sqlite.Model.Execution.Dispatch.ReplyProjection
public import Belay.Sqlite.Model.Execution.Dispatch.RowSearch
public import Belay.Core.Symbolic.Exec

public section

set_option doc.verso true

/-! Compare all projected replies before restricting the next frontier.
Keep the candidate that actually produced each reply. -/

namespace Belay.Sqlite.Model.RowSearch

open Belay.Core.Symbolic

variable {α β : Type}

/-- Collect examples paired with their own compact successors. Use a
stop only with a transfer justifying the early successor and cleanup. -/
def project [DecidableEq α] (result : RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) (wanted : β) : List (β × RowCandidate) :=
  result.replies.flatMap fun pair => p.examples stop wanted pair.2 pair.1

/-- Detect coverage lost by the underlying search or by projection of
a predicate-only result. A false result still permits positive evidence. -/
def covered (result : RowSearch) : Bool :=
  result.gap.isNone && result.replies.all fun pair => ReplyProjection.listed pair.1

/-- Preserve explicit search results so this pass never re-evaluates
a statement to obtain its coverage and diagnostics. Apply the state
limit across all input slots together. -/
def select [DecidableEq α] [DecidableEq β] (results : List RowSearch)
    (p : ReplyProjection α β) (stop : Option Nat) (wanted : β) (limit : Option Nat) :
    Selection β RowCandidate :=
  Selection.collect wanted (results.flatMap fun r => r.project p stop wanted) limit

end Belay.Sqlite.Model.RowSearch
