module

public import Belay.Sqlite.Model.Resolution.Scope.ValueIssue
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Numeric literals in resolved query expressions. -/

namespace Belay.Sqlite.Model

/-- The value of a numeric literal in a query ({lit}`codeInteger` and {lit}`codeReal`):
an integer as in {name}`numericValue`; a REAL by {name}`realLiteral`; and the
{lit}`hex literal too big` error for a hexadecimal literal outside 64 bits, also
after negation. -/
def queryNumeric (text : String) (negated : Bool) : Except ValueIssue Value :=
  let chars := text.toList.filter (· ≠ '_')
  match numericValue text negated, startsHex chars with
  | .integer value, _ => .ok (.integer value)
  | .hexTooBig, _ | .real, true => .error (.prepare (.hexLiteralTooBig (hexErrorText text negated)))
  | .real, false => .ok (realLiteral chars negated)

end Belay.Sqlite.Model
