module

public section

set_option doc.verso true

/-! Bounds for signed SQLite integers. -/

namespace Belay.Sqlite.Model

/-- The least 64-bit signed integer. -/
def int64Minimum : Int := -(2 ^ 63)

/-- The greatest 64-bit signed integer. -/
def int64Maximum : Int := 2 ^ 63 - 1

end Belay.Sqlite.Model
