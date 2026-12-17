module

public import Belay.Sqlite.Model.Expressions.Comparison
import all Belay.Sqlite.Model.Expressions.Comparison

public section

set_option doc.verso true

/-! The collation order lets proofs reason about sorting by SQL keys. -/

namespace Belay.Sqlite.Model

/-- For every collation, {name}`Collation.compare` is a transitive, oriented comparison, as
a sort and a grouping need: it is {name}`Value.compare` of the keys. -/
instance (collation : Collation) : Std.TransCmp collation.compare where
  eq_swap := Std.OrientedCmp.eq_swap (cmp := Value.compare)
  isLE_trans := Std.TransCmp.isLE_trans (cmp := Value.compare)

end Belay.Sqlite.Model
