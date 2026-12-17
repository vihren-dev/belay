module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep

public section

set_option doc.verso true

/-!
# The kind of a source of a query block

The meaning of one query block covers a query whose sources are no derived source. This file gives
the test of that kind ({lit}`Source.isSubquery`). It has no theorems, so the readiness check can
read it without the laws of the bag of the source rows.
-/

namespace Belay.Sqlite.Model.Resolved

/-- Whether the source is a derived source ({name}`Source.subquery`). -/
def Source.isSubquery : Source → Bool
  | .subquery .. => true
  | .table _ | .initialTable _ | .each .. | .pragma _ => false

end Belay.Sqlite.Model.Resolved
