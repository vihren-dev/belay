module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.QueryAffinity
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The built-in functions of the pinned SQLite library (ADR 0015, D1): each name that a call
can name, with the numbers of arguments that its scalar, aggregate or window form accepts,
as {lit}`PRAGMA function_list` of SQLite 3.51.0 gives them: the 141 built-in names, and
{lit}`match`, which the library registers apart and which fails when it runs. Resolution reports
SQLite's {lit}`no such function` and {lit}`wrong number of arguments` from it. A test compares
the table with the native library. -/

namespace Belay.Sqlite.Model

/-- The numbers of arguments that one form of a function accepts: a list of exact numbers,
or every number from a minimum. For example, {lean}`Arity.counts [1, 2]` is the arity of
{lit}`trim`, and {lean}`Arity.atLeast 2` that of {lit}`coalesce`. -/
inductive Arity where
  /-- Exactly one of these numbers of arguments. -/
  | counts (accepted : List Nat)
  /-- Any number of arguments from the minimum on. -/
  | atLeast (minimum : Nat)
  deriving Repr, DecidableEq

/-- Whether the arity accepts the number of arguments. -/
def Arity.accepts : Arity → Nat → Bool
  | .counts accepted, count => accepted.contains count
  | .atLeast minimum, count => minimum ≤ count

/-- A built-in function: the arity of each of its forms, none for a form that it does not
have. {lit}`min` and {lit}`max` have a scalar and an aggregate form; a window function such as
{lit}`rank` has only a window form. -/
structure BuiltinFunction where
  /-- The arity of the scalar function. -/
  scalar : Option Arity := none
  /-- The arity of the aggregate function, which also runs as a window function. -/
  aggregate : Option Arity := none
  /-- The arity of a function that runs only as a window function. -/
  window : Option Arity := none
  deriving Repr, DecidableEq

/-- Whether some form of the function accepts the number of arguments. -/
def BuiltinFunction.accepts (function : BuiltinFunction) (count : Nat) : Bool :=
  [function.scalar, function.aggregate, function.window].any fun arity => arity.any (·.accepts count)

/-- Whether the call is the aggregate form: the aggregate accepts the number of arguments.
SQLite prefers the form whose number of arguments matches exactly, so {lit}`max(x)` is the
aggregate and {lit}`max(x, y)` the scalar function. -/
def BuiltinFunction.isAggregateCall (function : BuiltinFunction) (count : Nat) : Bool :=
  function.aggregate.any (·.accepts count)

/-- The built-in function that a folded name names ({lit}`normalizeIdentifier`), or none for a
name that is no function of the library. -/
def builtinFunction? : String → Option BuiltinFunction
  | "->" => some { scalar := some (.counts [2]) }
  | "->>" => some { scalar := some (.counts [2]) }
  | "abs" => some { scalar := some (.counts [1]) }
  | "acos" => some { scalar := some (.counts [1]) }
  | "acosh" => some { scalar := some (.counts [1]) }
  | "asin" => some { scalar := some (.counts [1]) }
  | "asinh" => some { scalar := some (.counts [1]) }
  | "atan" => some { scalar := some (.counts [1]) }
  | "atan2" => some { scalar := some (.counts [2]) }
  | "atanh" => some { scalar := some (.counts [1]) }
  | "avg" => some { aggregate := some (.counts [1]) }
  | "ceil" => some { scalar := some (.counts [1]) }
  | "ceiling" => some { scalar := some (.counts [1]) }
  | "changes" => some { scalar := some (.counts [0]) }
  | "char" => some { scalar := some (.atLeast 0) }
  | "coalesce" => some { scalar := some (.atLeast 2) }
  | "concat" => some { scalar := some (.atLeast 1) }
  | "concat_ws" => some { scalar := some (.atLeast 2) }
  | "cos" => some { scalar := some (.counts [1]) }
  | "cosh" => some { scalar := some (.counts [1]) }
  | "count" => some { aggregate := some (.counts [0, 1]) }
  | "cume_dist" => some { window := some (.counts [0]) }
  | "current_date" => some { scalar := some (.counts [0]) }
  | "current_time" => some { scalar := some (.counts [0]) }
  | "current_timestamp" => some { scalar := some (.counts [0]) }
  | "date" => some { scalar := some (.atLeast 0) }
  | "datetime" => some { scalar := some (.atLeast 0) }
  | "degrees" => some { scalar := some (.counts [1]) }
  | "dense_rank" => some { window := some (.counts [0]) }
  | "exp" => some { scalar := some (.counts [1]) }
  | "first_value" => some { window := some (.counts [1]) }
  | "floor" => some { scalar := some (.counts [1]) }
  | "format" => some { scalar := some (.atLeast 0) }
  | "glob" => some { scalar := some (.counts [2]) }
  | "group_concat" => some { aggregate := some (.counts [1, 2]) }
  | "hex" => some { scalar := some (.counts [1]) }
  | "if" => some { scalar := some (.atLeast 2) }
  | "ifnull" => some { scalar := some (.counts [2]) }
  | "iif" => some { scalar := some (.atLeast 2) }
  | "instr" => some { scalar := some (.counts [2]) }
  | "json" => some { scalar := some (.counts [1]) }
  | "json_array" => some { scalar := some (.atLeast 0) }
  | "json_array_length" => some { scalar := some (.counts [1, 2]) }
  | "json_error_position" => some { scalar := some (.counts [1]) }
  | "json_extract" => some { scalar := some (.atLeast 0) }
  | "json_group_array" => some { aggregate := some (.counts [1]) }
  | "json_group_object" => some { aggregate := some (.counts [2]) }
  | "json_insert" => some { scalar := some (.atLeast 0) }
  | "json_object" => some { scalar := some (.atLeast 0) }
  | "json_patch" => some { scalar := some (.counts [2]) }
  | "json_pretty" => some { scalar := some (.counts [1, 2]) }
  | "json_quote" => some { scalar := some (.counts [1]) }
  | "json_remove" => some { scalar := some (.atLeast 0) }
  | "json_replace" => some { scalar := some (.atLeast 0) }
  | "json_set" => some { scalar := some (.atLeast 0) }
  | "json_type" => some { scalar := some (.counts [1, 2]) }
  | "json_valid" => some { scalar := some (.counts [1, 2]) }
  | "jsonb" => some { scalar := some (.counts [1]) }
  | "jsonb_array" => some { scalar := some (.atLeast 0) }
  | "jsonb_extract" => some { scalar := some (.atLeast 0) }
  | "jsonb_group_array" => some { aggregate := some (.counts [1]) }
  | "jsonb_group_object" => some { aggregate := some (.counts [2]) }
  | "jsonb_insert" => some { scalar := some (.atLeast 0) }
  | "jsonb_object" => some { scalar := some (.atLeast 0) }
  | "jsonb_patch" => some { scalar := some (.counts [2]) }
  | "jsonb_remove" => some { scalar := some (.atLeast 0) }
  | "jsonb_replace" => some { scalar := some (.atLeast 0) }
  | "jsonb_set" => some { scalar := some (.atLeast 0) }
  | "julianday" => some { scalar := some (.atLeast 0) }
  | "lag" => some { window := some (.counts [1, 2, 3]) }
  | "last_insert_rowid" => some { scalar := some (.counts [0]) }
  | "last_value" => some { window := some (.counts [1]) }
  | "lead" => some { window := some (.counts [1, 2, 3]) }
  | "length" => some { scalar := some (.counts [1]) }
  | "like" => some { scalar := some (.counts [2, 3]) }
  | "likelihood" => some { scalar := some (.counts [2]) }
  | "likely" => some { scalar := some (.counts [1]) }
  | "ln" => some { scalar := some (.counts [1]) }
  | "load_extension" => some { scalar := some (.counts [1, 2]) }
  | "log" => some { scalar := some (.counts [1, 2]) }
  | "log10" => some { scalar := some (.counts [1]) }
  | "log2" => some { scalar := some (.counts [1]) }
  | "lower" => some { scalar := some (.counts [1]) }
  | "ltrim" => some { scalar := some (.counts [1, 2]) }
  | "match" => some { scalar := some (.counts [2]) }
  | "max" => some { scalar := some (.atLeast 1), aggregate := some (.counts [1]) }
  | "median" => some { aggregate := some (.counts [1]) }
  | "min" => some { scalar := some (.atLeast 1), aggregate := some (.counts [1]) }
  | "mod" => some { scalar := some (.counts [2]) }
  | "nth_value" => some { window := some (.counts [2]) }
  | "ntile" => some { window := some (.counts [1]) }
  | "nullif" => some { scalar := some (.counts [2]) }
  | "octet_length" => some { scalar := some (.counts [1]) }
  | "percent_rank" => some { window := some (.counts [0]) }
  | "percentile" => some { aggregate := some (.counts [2]) }
  | "percentile_cont" => some { aggregate := some (.counts [2]) }
  | "percentile_disc" => some { aggregate := some (.counts [2]) }
  | "pi" => some { scalar := some (.counts [0]) }
  | "pow" => some { scalar := some (.counts [2]) }
  | "power" => some { scalar := some (.counts [2]) }
  | "printf" => some { scalar := some (.atLeast 0) }
  | "quote" => some { scalar := some (.counts [1]) }
  | "radians" => some { scalar := some (.counts [1]) }
  | "random" => some { scalar := some (.counts [0]) }
  | "randomblob" => some { scalar := some (.counts [1]) }
  | "rank" => some { window := some (.counts [0]) }
  | "replace" => some { scalar := some (.counts [3]) }
  | "round" => some { scalar := some (.counts [1, 2]) }
  | "row_number" => some { window := some (.counts [0]) }
  | "rtrim" => some { scalar := some (.counts [1, 2]) }
  | "sign" => some { scalar := some (.counts [1]) }
  | "sin" => some { scalar := some (.counts [1]) }
  | "sinh" => some { scalar := some (.counts [1]) }
  | "sqlite_compileoption_get" => some { scalar := some (.counts [1]) }
  | "sqlite_compileoption_used" => some { scalar := some (.counts [1]) }
  | "sqlite_log" => some { scalar := some (.counts [2]) }
  | "sqlite_source_id" => some { scalar := some (.counts [0]) }
  | "sqlite_version" => some { scalar := some (.counts [0]) }
  | "sqrt" => some { scalar := some (.counts [1]) }
  | "strftime" => some { scalar := some (.atLeast 0) }
  | "string_agg" => some { aggregate := some (.counts [2]) }
  | "substr" => some { scalar := some (.counts [2, 3]) }
  | "substring" => some { scalar := some (.counts [2, 3]) }
  | "subtype" => some { scalar := some (.counts [1]) }
  | "sum" => some { aggregate := some (.counts [1]) }
  | "tan" => some { scalar := some (.counts [1]) }
  | "tanh" => some { scalar := some (.counts [1]) }
  | "time" => some { scalar := some (.atLeast 0) }
  | "timediff" => some { scalar := some (.counts [2]) }
  | "total" => some { aggregate := some (.counts [1]) }
  | "total_changes" => some { scalar := some (.counts [0]) }
  | "trim" => some { scalar := some (.counts [1, 2]) }
  | "trunc" => some { scalar := some (.counts [1]) }
  | "typeof" => some { scalar := some (.counts [1]) }
  | "unhex" => some { scalar := some (.counts [1, 2]) }
  | "unicode" => some { scalar := some (.counts [1]) }
  | "unistr" => some { scalar := some (.counts [1]) }
  | "unistr_quote" => some { scalar := some (.counts [1]) }
  | "unixepoch" => some { scalar := some (.atLeast 0) }
  | "unlikely" => some { scalar := some (.counts [1]) }
  | "upper" => some { scalar := some (.counts [1]) }
  | "zeroblob" => some { scalar := some (.counts [1]) }
  | _ => none

/-! Calls after their arguments are resolved: {lit}`COALESCE`, the JSON functions of ADR
0012, amendment 5, slices 6b and 6c, and the date and time functions of slice 6f. A call
keeps its arguments in written order. -/

/-- The number of arguments in a list. -/
def Resolved.Arguments.length : Resolved.Arguments → Nat
  | .nil => 0
  | .cons _ tail => tail.length + 1

/-- {lit}`COALESCE` of arguments in order: the first argument that is not NULL, as a chain
of {lit}`Resolved.Expr.coalesce`; NULL without arguments. -/
def coalesceOf : Resolved.Arguments → Resolved.Expr
  | .nil => .literal .null
  | .cons head .nil => head
  | .cons head tail => .coalesce head (coalesceOf tail)

/-- The JSON function that a folded name names, if any. -/
def jsonFunctionNamed (name : String) : Option Resolved.JsonFunction :=
  match normalizeIdentifier name with
  | "json_extract" => some .extract
  | "->" => some .arrowJson
  | "->>" => some .arrowValue
  | "json_type" => some .typeName
  | "json_valid" => some .valid
  | "json_array_length" => some .arrayLength
  | "json" => some .json
  | "json_quote" => some .quote
  | "json_array" => some .array
  | "json_object" => some .object
  | "json_set" => some .set
  | "json_insert" => some .insert
  | "json_replace" => some .replace
  | "json_remove" => some .remove
  | "json_patch" => some .patch
  | "json_pretty" => some .pretty
  | "json_error_position" => some .errorPosition
  | "jsonb" => some .jsonb
  | "jsonb_extract" => some .jsonbExtract
  | "jsonb_array" => some .jsonbArray
  | "jsonb_object" => some .jsonbObject
  | "jsonb_set" => some .jsonbSet
  | "jsonb_insert" => some .jsonbInsert
  | "jsonb_replace" => some .jsonbReplace
  | "jsonb_remove" => some .jsonbRemove
  | "jsonb_patch" => some .jsonbPatch
  | _ => none

/-- Whether the expression itself passes on the value of one of its arguments with its JSON
subtype: {lit}`COALESCE`, {lit}`iif`, {lit}`nullif`, {lit}`min`, {lit}`max` and a scalar subquery; its parts are not
inspected. -/
def Resolved.Expr.passesValue : Resolved.Expr → Bool
  | .coalesce .. | .scalar .iif _ | .scalar (.nullif _) _ | .scalar (.min _) _ | .scalar (.max _) _
  | .subquery _ => true
  | .scalar .typeof _ | .scalar .length _ | .scalar .octetLength _ | .scalar .abs _ | .scalar .sign _
  | .scalar .zeroblob _ | .scalar .like _ | .scalar .glob _ | .scalar .lower _ | .scalar .upper _
  | .scalar .substr _ | .scalar .instr _ | .scalar .replace _ | .scalar (.trim _) _ | .scalar .hex _
  | .scalar .unhex _ | .scalar .quote _ | .scalar .unistrQuote _ | .scalar .char _ | .scalar .unicode _
  | .scalar .unistr _ | .scalar .concat _ | .scalar .pipes _ | .scalar .concatWs _ | .scalar .round _ | .scalar .floor _
  | .scalar .ceil _ | .scalar .trunc _ | .scalar .sqrt _ | .scalar .pi _ | .scalar .degrees _
  | .scalar .radians _ | .scalar .mod _ | .scalar .printf _ | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic ..
  | .cast .. | .json .. | .now _ | .date .. | .exists .. | .inQuery .. | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => false

/-- Whether the expression itself is a scalar subquery, whose value may have the JSON subtype
of a JSON call in the subquery, which the expression does not show; its parts are not
inspected. -/
def Resolved.Expr.isSubquery : Resolved.Expr → Bool
  | .subquery _ => true
  | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .arithmetic .. | .cast ..
  | .coalesce .. | .json .. | .now _ | .date .. | .scalar .. | .exists .. | .inQuery .. | .inList .. | .aggregateValue _
  | .parameter _ | .counter _ => false

/-- Whether the JSON subtype of an argument is not described: the argument passes on a value
({name}`Resolved.Expr.passesValue`) and has a JSON call or a scalar subquery inside
({name}`Resolved.Expr.isSubquery`). A direct JSON call is described ({lit}`Expr.givesJson`),
and any other expression gives no subtype. -/
def Resolved.Expr.subtypeUndescribed (argument : Resolved.Expr) : Bool :=
  argument.passesValue && (argument.any Resolved.Expr.isJsonCall || argument.any Resolved.Expr.isSubquery)

/-- The arguments of a call in written order. -/
def Resolved.Arguments.toList : Resolved.Arguments → List Resolved.Expr
  | .nil => []
  | .cons head tail => head :: tail.toList

/-- A JSON call of the named function over resolved arguments, or SQLite's
{lit}`wrong number of arguments to function %s()` when the function does not accept their
number; SQLite checks the number after it resolves the arguments. An argument that the
function reads as an SQL value ({name}`Resolved.JsonFunction.valuePositions`) whose subtype is
not described ({name}`Resolved.Expr.subtypeUndescribed`) is the restriction
{lit}`json-subtype`. -/
def jsonCall (name : String) (function : Resolved.JsonFunction) (arguments : Resolved.Arguments) :
    Except ValueIssue Operand :=
  if !function.accepts arguments.length then .error (.prepare (.wrongArgumentCount name))
  else if (function.valuePositions arguments.length).any fun position =>
      (arguments.toList.getD position (.literal .null)).subtypeUndescribed then
    .error (.restriction [] .jsonSubtype)
  else .ok (.json function arguments, none)

/-- The date and time function that a folded name names, if any. -/
def dateFunctionNamed (name : String) : Option Resolved.DateFunction :=
  match normalizeIdentifier name with
  | "date" => some .date
  | "time" => some .time
  | "datetime" => some .datetime
  | "julianday" => some .julianday
  | "unixepoch" => some .unixepoch
  | "strftime" => some .strftime
  | _ => none

/-- A date and time call over resolved arguments, with the clock value 0 until the
execution sets it. SQLite accepts any number of arguments, so the call never fails: the
arguments after the time value are modifiers (slice 6g). -/
def dateCall (function : Resolved.DateFunction) (arguments : Resolved.Arguments) :
    Except ValueIssue Operand :=
  .ok (.date function arguments, none)

/-! The time keywords and the parts of the pinned SQLite 3.51.0 {lit}`date.c` that the
date and time functions of {lit}`Date/` build on: the valid range of Julian days, the
civil date of a Julian day, 64-bit wrapping and the digit bytes. A keyword's value is its
date and time function without arguments ({lit}`TimeKeyword.value`).

{lit}`computeYMD` uses doubles. The integer formulas here give the same result for every
day number in the valid range; a check over all 5373486 day numbers confirmed it. -/

/-- The time keyword of a keyword as written, which SQLite compares without ASCII case:
{lit}`CURRENT_TIME`, {lit}`CURRENT_DATE`, or else {lit}`CURRENT_TIMESTAMP`, the only other
keyword that the frontend maps to {lit}`Syntax.Expr.currentTime`. -/
def timeKeywordNamed (keyword : String) : TimeKeyword :=
  match keyword.toLower with
  | "current_time" => .time
  | "current_date" => .date
  | _ => .timestamp

/-! Numeric literals in resolved query expressions. -/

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
