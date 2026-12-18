module

import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
public import Belay.Sqlite.Model.Resolution.Select.JoinUsing
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Select.JoinUsing

public section

set_option doc.verso true

/-! The name trace preserves the result of checking a USING clause. -/

namespace Belay.Sqlite.Model

/-- For every path and position of the joined source: they change only the trace of a name of
{lit}`USING`, not its result. Proof sketch: unfold both sides; they split on the same conditions and
the records leave the result unchanged. -/
@[traced_drop] theorem drop_usingNameCheckedTraced (coalesced : Bool) (left : Scope) (right : ScopeSource)
    (name : Identifier) (path : List Nat) (rightIndex : Nat) :
    (usingNameCheckedTraced coalesced left right name path rightIndex).drop = usingNameChecked coalesced left right name := by
  simp only [usingNameChecked, usingNameCheckedTraced, traced_drop]

end Belay.Sqlite.Model
