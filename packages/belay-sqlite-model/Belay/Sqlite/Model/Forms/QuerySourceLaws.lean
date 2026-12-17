module

public import Belay.Sqlite.Model.Forms.QueryTests
import all Belay.Sqlite.Model.Forms.QueryTests

public section

set_option doc.verso true

/-! Characterize a first table source independently of query evaluation. -/

namespace Belay.Sqlite.Model.Resolved

/-- A first table source is an inner source without a join condition.
Proof sketch: expand the constructor at the given table position. -/
theorem QuerySource.first_eq (position : Nat) :
    QuerySource.first position = { kind := .inner, source := .table position, condition := none } := by rfl

end Belay.Sqlite.Model.Resolved
