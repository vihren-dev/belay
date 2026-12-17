module

import all Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.TableReference
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Select.TableReference

public section

set_option doc.verso true

/-! Changing the source position changes the trace alone. -/

namespace Belay.Sqlite.Model

/-- For every position of the source in its {lit}`FROM`: the position changes only the trace of a table
lookup, not its result. Proof sketch: split on the cases of the lookup; the position is in the records only. -/
@[traced_drop] theorem drop_resolveTableReferenceTraced_index (catalog : Catalog) (path : List Nat)
    (reference : Syntax.TableReference) (index : Nat) (role : SourceKind) :
    (resolveTableReferenceTraced catalog path reference index role).drop =
      (resolveTableReferenceTraced catalog path reference 0 role).drop := by
  unfold resolveTableReferenceTraced
  split <;> rfl

end Belay.Sqlite.Model
