module

public import Belay.Sqlite.Model.Values.Core.Comparison

public section

set_option doc.verso true

/-! Time keywords in SQL literals. -/

namespace Belay.Sqlite.Model

/-- The three time keywords. -/
inductive TimeKeyword where
  /-- {lit}`CURRENT_TIME`: {lit}`HH:MM:SS`. -/
  | time
  /-- {lit}`CURRENT_DATE`: {lit}`YYYY-MM-DD`. -/
  | date
  /-- {lit}`CURRENT_TIMESTAMP`: {lit}`YYYY-MM-DD HH:MM:SS`. -/
  | timestamp
  deriving Repr, DecidableEq

end Belay.Sqlite.Model

/-! The date and time functions that a resolved expression calls (ADR 0012, amendment 5,
slice 6f). -/

namespace Belay.Sqlite.Model.Resolved

/-- A date and time function of ADR 0012, amendment 5, slice 6f. Each takes one time value
or none, which is {lit}`now`; {lit}`strftime` takes its format first. -/
inductive DateFunction where
  /-- {lit}`date(time-value)`: the text {lit}`YYYY-MM-DD`. -/
  | date
  /-- {lit}`time(time-value)`: the text {lit}`HH:MM:SS`. -/
  | time
  /-- {lit}`datetime(time-value)`: the text {lit}`YYYY-MM-DD HH:MM:SS`. -/
  | datetime
  /-- {lit}`julianday(time-value)`: the Julian day number as a REAL. -/
  | julianday
  /-- {lit}`unixepoch(time-value)`: the Unix time in seconds as an INTEGER. -/
  | unixepoch
  /-- {lit}`strftime(format, time-value)`: the time value as the format gives it. -/
  | strftime
  deriving Repr, DecidableEq

/-! Names of resolved JSON functions. -/

/-- A JSON function of ADR 0012, amendment 5, slices 6b and 6c, and of ADR 0015, slices 3 and 4: {lit}`json_extract`, the
operators {lit}`->` and {lit}`->>`, which SQLite's parser makes calls of the functions
{lit}`->` and {lit}`->>`, {lit}`json_type`, {lit}`json_valid`, {lit}`json_array_length`
and {lit}`json`. -/
inductive JsonFunction where
  /-- {lit}`json_extract(json, path, ...)`. -/
  | extract
  /-- {lit}`json -> path`: the selection as JSON text. -/
  | arrowJson
  /-- {lit}`json ->> path`: the selection as an SQL value. -/
  | arrowValue
  /-- {lit}`json_type(json [, path])`: the JSON type name. -/
  | typeName
  /-- {lit}`json_valid(json [, flags])`: 1 or 0. -/
  | valid
  /-- {lit}`json_array_length(json [, path])`: the number of elements. -/
  | arrayLength
  /-- {lit}`json(json)`: the rendered JSON text. -/
  | json
  /-- {lit}`json_quote(x)`: the SQL value as JSON. -/
  | quote
  /-- {lit}`json_array(x, ...)`. -/
  | array
  /-- {lit}`json_object(label, value, ...)`. -/
  | object
  /-- {lit}`json_set(json, path, value, ...)`: replace or add. -/
  | set
  /-- {lit}`json_insert(json, path, value, ...)`: add when missing. -/
  | insert
  /-- {lit}`json_replace(json, path, value, ...)`: replace when present. -/
  | replace
  /-- {lit}`json_remove(json, path, ...)`. -/
  | remove
  /-- {lit}`json_patch(target, patch)`: the RFC 7396 merge patch. -/
  | patch
  /-- {lit}`json_pretty(json [, indent])`. -/
  | pretty
  /-- {lit}`json_error_position(json)`. -/
  | errorPosition
  /-- {lit}`jsonb(json)`: the JSONB of the argument. -/
  | jsonb
  /-- {lit}`jsonb_extract(json, path, ...)`: a selected array or object as JSONB. -/
  | jsonbExtract
  /-- {lit}`jsonb_array(x, ...)`. -/
  | jsonbArray
  /-- {lit}`jsonb_object(label, value, ...)`. -/
  | jsonbObject
  /-- {lit}`jsonb_set(json, path, value, ...)`. -/
  | jsonbSet
  /-- {lit}`jsonb_insert(json, path, value, ...)`. -/
  | jsonbInsert
  /-- {lit}`jsonb_replace(json, path, value, ...)`. -/
  | jsonbReplace
  /-- {lit}`jsonb_remove(json, path, ...)`. -/
  | jsonbRemove
  /-- {lit}`jsonb_patch(target, patch)`. -/
  | jsonbPatch
  deriving Repr, DecidableEq

/-! The scalar functions of ADR 0015 (D2): one constructor for each function that
{lit}`Resolved.Expr.scalar` calls. The JSON and date and time functions keep their own forms
({lit}`JsonFunction`, {lit}`DateFunction`). -/

/-- Which ends {lit}`trim` cuts: {lit}`ltrim` the start, {lit}`rtrim` the end, {lit}`trim` both. -/
inductive TrimSide where
  /-- {lit}`ltrim`: the start. -/
  | leading
  /-- {lit}`rtrim`: the end. -/
  | trailing
  /-- {lit}`trim`: both ends. -/
  | both
  deriving Repr, DecidableEq

/-- A scalar function of ADR 0015 that resolution gives to {lit}`Resolved.Expr.scalar`. A
function that compares its arguments carries the collation that SQLite chooses for the call:
the collation of the left-most argument that has one, {lit}`BINARY` otherwise. For example,
{lit}`max(a, b)` over two columns without a collation is
{lean}`ScalarFunction.max Collation.binary`. -/
inductive ScalarFunction where
  /-- {lit}`typeof(x)`: the storage class of the value as text. -/
  | typeof
  /-- {lit}`length(x)`: the characters of text before a NUL, the bytes of a BLOB, the bytes
  of the text of a number. -/
  | length
  /-- {lit}`octet_length(x)`: the bytes of the value as text or BLOB. -/
  | octetLength
  /-- {lit}`abs(x)`. -/
  | abs
  /-- {lit}`sign(x)`: -1, 0 or 1 for a number, NULL otherwise. -/
  | sign
  /-- {lit}`zeroblob(n)`: a BLOB of {lit}`n` zero bytes. -/
  | zeroblob
  /-- {lit}`iif` and {lit}`if`: pairs of a condition and a value, and an optional last value. -/
  | iif
  /-- {lit}`nullif(x, y)`: NULL when the arguments are equal under the collation, else {lit}`x`. -/
  | nullif (collation : Collation)
  /-- Scalar {lit}`min(x, y, ...)`: NULL when an argument is NULL, else the least argument
  under the collation, the later one on a tie. -/
  | min (collation : Collation)
  /-- Scalar {lit}`max(x, y, ...)`: NULL when an argument is NULL, else the greatest argument
  under the collation, the earlier one on a tie. -/
  | max (collation : Collation)
  /-- {lit}`like(pattern, x [, escape])`, also the {lit}`LIKE` operator: 1 when {lit}`x` matches
  the pattern without ASCII case, else 0. -/
  | like
  /-- {lit}`glob(pattern, x)`, also the {lit}`GLOB` operator: 1 when {lit}`x` matches the pattern,
  else 0. -/
  | glob
  /-- {lit}`lower(x)`: ASCII letters in lower case. -/
  | lower
  /-- {lit}`upper(x)`: ASCII letters in upper case. -/
  | upper
  /-- {lit}`substr(x, start [, count])` and {lit}`substring`. -/
  | substr
  /-- {lit}`instr(x, y)`: the position of the first {lit}`y` in {lit}`x`. -/
  | instr
  /-- {lit}`replace(x, y, z)`. -/
  | replace
  /-- {lit}`trim`, {lit}`ltrim` and {lit}`rtrim`. -/
  | trim (side : TrimSide)
  /-- {lit}`hex(x)`. -/
  | hex
  /-- {lit}`unhex(x [, ignored])`. -/
  | unhex
  /-- {lit}`quote(x)`. -/
  | quote
  /-- {lit}`unistr_quote(x)`. -/
  | unistrQuote
  /-- {lit}`char(x, ...)`. -/
  | char
  /-- {lit}`unicode(x)`. -/
  | unicode
  /-- {lit}`unistr(x)`: the text with its Unicode escapes replaced. -/
  | unistr
  /-- The operator {lit}`x || y` (ADR 0018, D2), which no name calls: NULL when an operand is
  NULL, else the text of both. -/
  | pipes
  /-- {lit}`concat(x, ...)`. -/
  | concat
  /-- {lit}`concat_ws(separator, x, ...)`. -/
  | concatWs
  /-- {lit}`round(x [, digits])`. -/
  | round
  /-- {lit}`floor(x)`. -/
  | floor
  /-- {lit}`ceil(x)` and {lit}`ceiling(x)`. -/
  | ceil
  /-- {lit}`trunc(x)`. -/
  | trunc
  /-- {lit}`sqrt(x)`. -/
  | sqrt
  /-- {lit}`pi()`. -/
  | pi
  /-- {lit}`degrees(x)`: radians to degrees. -/
  | degrees
  /-- {lit}`radians(x)`: degrees to radians. -/
  | radians
  /-- {lit}`mod(x, y)`: the remainder of {lit}`fmod`. -/
  | mod
  /-- {lit}`printf(format, ...)` and {lit}`format(format, ...)`: the fields of SQLite's
  {lit}`sqlite3_str_vappendf` over the arguments. -/
  | printf
  deriving Repr, DecidableEq

/-- Whether the function itself can fail or give a value that the model does not describe:
{lit}`abs` of the smallest integer, a long {lit}`zeroblob`, and {lit}`like` and {lit}`glob` with
a long pattern or an {lit}`ESCAPE` that is not one character, and {lit}`unistr` with an invalid
escape, and {lit}`printf` with a width or precision above the model's limit. The other
functions fail only through their arguments. -/
def ScalarFunction.canFail : ScalarFunction → Bool
  | .abs | .zeroblob | .like | .glob | .unistr | .printf => true
  | .typeof | .length | .octetLength | .sign | .iif | .nullif _ | .min _ | .max _ | .lower | .upper | .substr
  | .instr | .replace | .trim _ | .hex | .unhex | .quote | .unistrQuote | .char | .unicode | .concat | .pipes
  | .concatWs | .round | .floor | .ceil | .trunc | .sqrt | .pi | .degrees | .radians | .mod => false

end Belay.Sqlite.Model.Resolved
