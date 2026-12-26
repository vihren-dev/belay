module

public import Belay.Sqlite.Model.Values.DateTime.Functions
import all Belay.Sqlite.Model.Values.Core.Names
import all Belay.Sqlite.Model.Values.DateTime.Core
import all Belay.Sqlite.Model.Values.DateTime.Functions
import all Belay.Sqlite.Model.Values.Scalar.NumericText
import all Belay.Sqlite.Model.Values.Scalar.Text

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- At every clock accepted by {name}`validJulianDay`, {lit}`datetime('now')` has the
same value as {lit}`datetime()`, the function used by {lit}`CURRENT_TIMESTAMP`.
Proof sketch: the text argument reads the same clock as the empty argument list.
The additional range check succeeds by hypothesis. At zero both calls give NULL. -/
theorem datetime_now (clock : Int) (valid : validJulianDay clock = true) :
    Resolved.DateFunction.datetime.value clock [.text nowKeyword] =
      Resolved.DateFunction.datetime.value clock [] := by
  have parsed : DateTime.ofArgument clock (.text nowKeyword) = DateTime.current clock := by rfl
  have args : DateTime.ofArguments clock [.text nowKeyword] = DateTime.ofArguments clock [] := by
    by_cases h : clock > 0 <;>
      simp [DateTime.ofArguments, parsed, DateTime.current, h, DateTime.applyModifiers,
        DateTime.computeJulianDay, valid]
  simp only [Resolved.DateFunction.value, args]

end Belay.Sqlite.Model
