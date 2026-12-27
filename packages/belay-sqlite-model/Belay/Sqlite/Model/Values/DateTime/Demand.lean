module

public import Belay.Sqlite.Model.Values.DateTime.Functions

public section

set_option doc.verso true

/-! Inspect the actual time argument after evaluation. Static clock
analysis only says whether an expression might read time. -/

namespace Belay.Sqlite.Model.Resolved

/-- Report whether the evaluated time argument needs a reading.
An omitted time argument defaults to now. A supplied parameter can
name a fixed date even if the statement might have needed time. -/
def timeDemand : List Value → Bool
  | [] => true
  | x :: _ => namesClock x

/-- Check whether the call needs time after its arguments are known.
A parameter can resolve to a null format. The first argument of strftime supplies the format. A null or
absent format returns SQL NULL without consulting the clock. -/
def DateFunction.demands (f : DateFunction) (args : List Value) : Bool :=
  match f with
  | .strftime => match args with
    | [] => false
    | format :: rest => format.sqliteValueText?.isSome && timeDemand rest
  | .julianday | .unixepoch | .datetime | .time | .date => timeDemand args

end Belay.Sqlite.Model.Resolved
