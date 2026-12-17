module

public import Belay.Sqlite.Model.Values.Scalar.Values

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The integer of a numeric value, if it is one. -/
def NumericValue.integer? : NumericValue → Option Int
  | .integer value => some value
  | .real | .hexTooBig => none

end Belay.Sqlite.Model
