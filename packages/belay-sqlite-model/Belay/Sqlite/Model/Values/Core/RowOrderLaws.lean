module

public import Belay.Sqlite.Model.Values.Core.RowOrder
import all Belay.Sqlite.Model.Values.Core.RowOrder

public section

set_option doc.verso true

/-! Equality of values in the result row order. -/

namespace Belay.Sqlite.Model.Resolved

/-- For each pair of values, {name}`compareNormal` returns equality if and only if the two
values are identical. Proof sketch: apply the lawful equality comparison for this order. -/
theorem compareNormal_eq_iff (first second : Value) : compareNormal first second = .eq ↔ first = second :=
  Std.LawfulEqCmp.compare_eq_iff_eq

end Belay.Sqlite.Model.Resolved
