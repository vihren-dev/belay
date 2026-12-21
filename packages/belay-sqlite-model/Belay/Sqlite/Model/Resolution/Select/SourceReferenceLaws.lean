module

import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
public import Belay.Sqlite.Model.Resolution.Select.SourceReference
import Belay.Sqlite.Model.Resolution.Select.TableReferenceLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Select.SourceReference

public section

set_option doc.verso true

/-! The trace records which name the reference resolver chose. -/

namespace Belay.Sqlite.Model

/-- For every position of the source in its {lit}`FROM`: the position changes only the trace of a table
reference, not its result. Proof sketch: the position appears only in the records of the table. -/
@[traced_drop] theorem drop_resolveReferenceTraced (catalog : Catalog) (path : List Nat)
    (reference : Syntax.TableReference)
    (queries : Nat → Except SourceIssue ScopeSource) (prefix_ : List Nat) (initial : Option Catalog) (index : Nat) :
    (resolveReferenceTraced catalog path reference queries prefix_ initial index).drop =
      resolveReference catalog path reference queries prefix_ initial := by
  unfold resolveReference resolveReferenceTraced
  repeat' split
  all_goals simp [traced_drop, drop_resolveTableReferenceTraced_index]

end Belay.Sqlite.Model
