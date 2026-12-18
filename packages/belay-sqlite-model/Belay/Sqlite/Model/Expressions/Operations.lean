module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Nonrecursive operations used by expression evaluation (ADR 0013, D2).
The evaluator binds parameters, compares values, applies scalar functions and
combines SQL truth values. The evaluation context also records the statement
clock and subquery results. -/

namespace Belay.Sqlite.Model

/-- A value bound to a parameter, as a statement reads it: a NaN REAL is NULL, because
{lit}`sqlite3_bind_double` binds a NaN as NULL; every other value is the same. -/
def boundValue : Value → Value
  | .real bits => if (Float.ofBits bits).isNaN then .null else .real bits
  | .null => .null
  | .integer value => .integer value
  | .text bytes => .text bytes
  | .blob bytes => .blob bytes

/-- The value of parameter {lit}`number` of a statement, from the values bound to its parameters
in order, as the statement reads it ({name}`boundValue`): NULL when no value is bound to it, as
for a statement that binds no values. Parameter numbers start at 1. -/
def parameterValue (parameters : List Value) (number : Nat) : Value :=
  boundValue (parameters.getD (number - 1) .null)

/-! The Values level of ADR 0012: SQLite's comparison of two stored values, as
"Comparison Expressions" and "Sort Order" of the pinned {lit}`datatype3.html`
state it. Each value maps to a sort key of three parts, compared in order: the
storage class, the exact number, and the bytes. -/


/-- The name of a collation in capitals, as SQLite registers it: {lit}`BINARY`, {lit}`NOCASE` or
{lit}`RTRIM`. {name}`Collation.named?` reads each name back. -/
def Collation.sqlName : Collation → String
  | .binary => "BINARY"
  | .nocase => "NOCASE"
  | .rtrim => "RTRIM"

/-- The bytes without trailing spaces (0x20), as {lit}`rtrimCollFunc` removes them. -/
def trimTrailingSpaces (bytes : List UInt8) : List UInt8 := (bytes.reverse.dropWhile (· == 32)).reverse

/-- The value that a collation compares in place of a value: TEXT with folded ASCII
capitals ({lit}`NOCASE`) or without trailing spaces ({lit}`RTRIM`); every other value, and
every value under {lit}`BINARY`, as it is. -/
def Collation.key : Collation → Value → Value
  | .binary, value => value
  | .nocase, .text bytes => .text (bytes.map lowerAscii)
  | .rtrim, .text bytes => .text (trimTrailingSpaces bytes)
  | .nocase, value@.null | .nocase, value@(.integer _) | .nocase, value@(.real _) | .nocase, value@(.blob _)
  | .rtrim, value@.null | .rtrim, value@(.integer _) | .rtrim, value@(.real _) | .rtrim, value@(.blob _) => value

/-- SQLite's comparison of two values under a collation: {name}`Value.compare` of their
collation keys ({name}`Collation.key`). Under {lit}`BINARY` it is {name}`Value.compare`. -/
def Collation.compare (collation : Collation) (left right : Value) : Ordering :=
  Value.compare (collation.key left) (collation.key right)

/-- Whether an ordering satisfies the operator, for operands that are not NULL. -/
def Comparison.holds : Comparison → Ordering → Bool
  | .eq, order | .is, order => order == .eq
  | .ne, order | .isNot, order => order != .eq
  | .lt, order => order == .lt
  | .le, order => order != .gt
  | .gt, order => order == .gt
  | .ge, order => order != .lt

/-- A truth value as SQLite gives it: the integer 1 or 0. -/
def truth (holds : Bool) : Value := .integer (if holds then 1 else 0)

/-- The value of a comparison of two values, after affinity is applied, under a collation
({name}`Collation.compare`, {lit}`BINARY` when none is given). The six ordinary operators give
NULL when an operand is NULL. {lit}`IS` is true for two NULLs and false for one; {lit}`IS NOT`
is its negation. -/
def Comparison.apply (operator : Comparison) (left right : Value) (collation : Collation := .binary) : Value :=
  match operator with
  | .is | .isNot =>
    if left.isNull || right.isNull then truth ((left.isNull && right.isNull) == (operator == .is))
    else truth (operator.holds (collation.compare left right))
  | .eq | .ne | .lt | .le | .gt | .ge =>
    if left.isNull || right.isNull then .null else truth (operator.holds (collation.compare left right))

/-! SQLite's time keywords use the statement clock. Each keyword calls the
corresponding date or time function without arguments (ADR 0012, amendment 5). -/

/-- The date and time function that a time keyword calls without arguments, as SQLite's
{lit}`ctimeFunc`, {lit}`cdateFunc` and {lit}`ctimestampFunc` do: {lit}`time`, {lit}`date`
and {lit}`datetime`. -/
def TimeKeyword.dateFunction : TimeKeyword → Resolved.DateFunction
  | .time => .time
  | .date => .date
  | .timestamp => .datetime

/-- The value that SQLite gives for the keyword when the statement's clock, as the VFS
method {lit}`xCurrentTimeInt64` returns it (Julian-day milliseconds), is {lit}`clock`: the
value of its date and time function without arguments ({name}`TimeKeyword.dateFunction`).
It is NULL for a clock of zero or less, where {lit}`setDateTimeToCurrent` fails, and text
otherwise. -/
def TimeKeyword.value (keyword : TimeKeyword) (clock : Int) : Value :=
  keyword.dateFunction.value clock []

/-! The parts of expression evaluation that are not recursive (ADR 0013, D2): the
{lit}`Fault` of a part and how faults combine, the fault of a JSON or scalar function
result, SQLite's truth test of a value, and the operands of a comparison after its affinity. -/

namespace Resolved

/-- Whether a JSON function of an expression fails over a row. Use
{lean}`Fault.none` for an expression without a failing call. -/
inductive Fault where
  /-- No JSON call fails. -/
  | none
  /-- A JSON call fails, but SQLite may skip it, or its error is one that the model does
  not describe; also a value that the model does not describe, such as the first row of a
  scalar subquery that SQLite's plan chooses. -/
  | may
  /-- A JSON call fails where SQLite certainly evaluates it, with an error that the
  model describes. -/
  | must
  deriving Repr, DecidableEq

/-- The fault of two parts that SQLite both evaluates: the stronger one,
{lean}`Fault.may.join Fault.must = Fault.must`. -/
def Fault.join : Fault → Fault → Fault
  | .none, other => other
  | .may, .must => .must
  | .may, .none | .may, .may => .may
  | .must, .none | .must, .may | .must, .must => .must

/-- The fault of a part that SQLite may skip: a certain failure becomes possible,
{lean}`Fault.must.soften = Fault.may`. -/
def Fault.soften : Fault → Fault
  | .must => .may
  | .none => .none
  | .may => .may

/-- The fault of one JSON function result: {lit}`must` for malformed JSON, a bad path, bad
{lit}`json_valid` flags, the argument errors of {lit}`json_object` and the edit functions, and
{lit}`JSON cannot hold BLOB values` for a stored BLOB that is not JSONB, which the model
describes; {lit}`may` for JSONB that the model does not read (not valid, or not in the encoding
of its tree) and for the error position of malformed JSON, which it does not describe;
{lit}`none` for a value. -/
def Fault.ofJson : Except Json.JsonError Value → Fault
  | .error .malformed | .error (.badPath _) | .error .badFlags | .error .objectArgumentCount
  | .error .labelNotText | .error (.editArgumentCount _) | .error .blobValue => .must
  | .error .blobArgument | .error .unmodeledPosition => .may
  | .ok _ => .none

/-- Whether a REAL is not zero, as a condition. -/
def realTruthy (bits : UInt64) : Bool := (realScaled bits).any (· != 0)

/-- Whether a value is true as a condition, as SQLite's {lit}`sqlite3VdbeBooleanValue` gives
it: an integer that is not zero, a REAL that is not zero, and TEXT or BLOB whose numeric
prefix ({name}`atof`) is not zero; NULL is not true. So {lit}`'1ab'` and {lit}`'0.9'` are
true and {lit}`'abc'` is not. -/
def truthy : Value → Bool
  | .integer value => value != 0
  | .real bits => realTruthy bits
  | .text bytes | .blob bytes => realTruthy (atof bytes).1.toBits
  | .null => false

/-- Whether a value is false as a condition: not NULL and not true. -/
def falsy (value : Value) : Bool := !value.isNull && !truthy value

/-- The fault of a scalar function result: {lit}`must` for a failure that SQLite reports,
{lit}`may` for a value that the model does not describe, {lit}`none` for a value. -/
def Fault.ofFunction : Except FunctionFailure Value → Fault
  | .error .error => .must
  | .error .unmodeled => .may
  | .ok _ => .none

/-- The value of {lit}`iif` over its argument values, as SQLite's {lit}`CASE` code computes it:
the value after the first condition that is true ({name}`truthy`), else the last value of an
odd number of arguments, else NULL. For example, {lean}`iifValue [.integer 0, .integer 1, .integer 2] = .integer 2`. -/
def iifValue : List Value → Value
  | [] => .null
  | [value] => value
  | condition :: value :: rest => if truthy condition then value else iifValue rest

/-- A comparison operand after a numeric affinity: TEXT that looks like a number becomes
that number ({name}`numericText`); every other value stays, so an integer never goes
through a double. -/
def numericOperand : Value → Value
  | .text bytes => numericText bytes
  | value@(.null) | value@(.integer _) | value@(.real _) | value@(.blob _) => value

/-- Whether a value is TEXT. -/
def _root_.Belay.Sqlite.Model.Value.isText : Value → Bool
  | .text _ => true
  | .null | .integer _ | .real _ | .blob _ => false

/-- The operands of a comparison after SQLite applies its affinity (the comparison
opcodes of {lit}`sqlite3VdbeExec`): with INTEGER, REAL or NUMERIC, each TEXT operand that
looks like a number becomes that number ({name}`numericOperand`); with TEXT, when an operand
is TEXT, each number becomes its text ({name}`Value.store`), which the order would also give
otherwise; with BLOB or none, the operands stay. -/
def comparisonOperands : Option Affinity → Value → Value → Value × Value
  | some .integer, left, right | some .real, left, right | some .numeric, left, right =>
    (numericOperand left, numericOperand right)
  | some .text, left, right =>
    if left.isText || right.isText then (Value.store .text left, Value.store .text right) else (left, right)
  | some .blob, left, right | none, left, right => (left, right)

/-- How SQLite ends the run of a query, before the model softens the faults of a subquery
(ADR 0019, D3): a compound {lit}`SELECT` reads it for each of its terms, because SQLite runs a
term of a statement's compound as its own query. Use {lean}`RunEnd.done` for a run without a
failure. -/
inductive RunEnd where
  /-- The run ends without a failure. -/
  | done
  /-- The run may fail, or fails in a way that the model does not describe. -/
  | may
  /-- A function call certainly fails, with {lit}`Fault.must`. -/
  | function
  /-- An aggregate certainly overflows. {lit}`grouped` is true for a query with
  {lit}`GROUP BY`, which may give the rows of earlier groups before the error. -/
  | overflow (grouped : Bool)
  /-- A value of {lit}`LIMIT` or {lit}`OFFSET` is not an integer: {lit}`datatype mismatch`. -/
  | mismatch
  deriving Repr, DecidableEq

/-- The rows that a subquery gives for one outer row, with the fault of its evaluation
(ADR 0018, D1), and whether SQLite's plan can change the rows that a scalar subquery or
{lit}`IN` reads, and whether its complete rows are certain for a source of {lit}`FROM`.
Use {lean}`true` for the certainty flags when the respective values are certain. -/
structure SubqueryRun where
  /-- The result rows, in the order of the subquery. -/
  rows : List (List Value)
  /-- The fault of the subquery's expressions. -/
  fault : Fault
  /-- Whether the first value of the first row is the same in every order in which SQLite
  may give the rows; a scalar subquery reads it. -/
  firstCertain : Bool := true
  /-- Whether the first values of the rows are the same in every order in which SQLite may
  give the rows, as a multiset; {lit}`IN` reads them. -/
  rowsCertain : Bool := true
  /-- Whether the complete result rows are the same multiset in every permitted order.
  A derived source reads every column, so certainty of only the first column is insufficient. -/
  sourceCertain : Bool := true
  /-- How the run ended without the softened fault ({name}`RunEnd`), which a compound
  {lit}`SELECT` reads for its terms. -/
  ending : RunEnd := .done

/-- What the evaluation of an expression reads besides its row (ADR 0018, D1): the
statement's clock value in Julian-day milliseconds, the results of the statement's
subqueries, by index, for the row of the expression that reads them, and the values bound to
the statement's parameters (ADR 0019, D1), and the counters of the connection (ADR 0024, D2). Use {lit}`EvalContext.plain` for a statement
without subqueries and without values. -/
structure EvalContext where
  /-- The statement's clock value. -/
  clock : Int
  /-- The results of subquery {lit}`index` for an outer row. -/
  subqueries : Nat → List Value → SubqueryRun
  /-- The values of the query's aggregates over the current group (ADR 0018, D3); empty
  outside the group of an aggregate query. -/
  aggregates : List Value := []
  /-- The values bound to the statement's parameters: item {lit}`n` from 1 is the value of
  parameter {lit}`n`. Empty for a statement that binds none, so that each parameter is NULL. -/
  parameters : List Value := []
  /-- The counters of the connection before the statement (ADR 0024, D2), which
  {lit}`changes()`, {lit}`total_changes()` and {lit}`last_insert_rowid()` read. A counter that
  the context does not know reads as NULL, and the run of the statement is then not described. -/
  counters : Counters := {}

/-- The context of a statement without subqueries at a clock value: a subquery that it
names gives no rows and no fault, which resolution never needs. -/
def EvalContext.plain (clock : Int) : EvalContext :=
  { clock, subqueries := fun _ _ => { rows := [], fault := .none } }

/-- Every subquery index gives a faultless run for every outer row. -/
def EvalContext.Quiet (context : EvalContext) : Prop :=
  ∀ index row, (context.subqueries index row).fault = .none

/-- For every index and outer row, both reader flags are true. The scalar reader has a
certain first value ({name}`SubqueryRun.firstCertain`). The membership reader has a certain
multiset of first-column values ({name}`SubqueryRun.rowsCertain`). -/
def EvalContext.Certain (context : EvalContext) : Prop :=
  ∀ index row, (context.subqueries index row).firstCertain = true ∧
    (context.subqueries index row).rowsCertain = true

/-! The values of the scalar functions of ADR 0015 over their argument values, as SQLite
3.51.0's {lit}`func.c` computes them. A failure that SQLite reports while the statement runs
is the failure {lit}`error`; a value that the model does not describe is {lit}`unmodeled`. {lit}`iif` is lazy, so
expression evaluation computes it, and {lit}`apply` gives it NULL. A number of arguments that
the catalog does not accept gives NULL. -/

/-- The value of a scalar function over its argument values, or its failure. The number of
arguments is the one that resolution checked against the catalog; another number gives
NULL.
* {lit}`typeof` is {name}`typeName`; {lit}`length` counts {name}`utf8Length` for text, and the
  bytes of a BLOB or of the text of a number; {lit}`octet_length` counts bytes.
* {lit}`abs` of an integer is its magnitude, and of the smallest integer
  {name}`FunctionFailure.error`; of any other value but NULL the magnitude of its double.
* {lit}`sign` is the sign of a number, also of text that reads as a number, else NULL.
* {lit}`zeroblob` makes zero bytes, none for a negative size.
* {lit}`nullif` is NULL when its arguments compare equal under the collation.
* {lit}`min` replaces the best argument unless the best is less ({lit}`mask` 0 of
  {lit}`minmaxFunc`), {lit}`max` only when the best is less. -/
def ScalarFunction.apply : ScalarFunction → List Value → Except FunctionFailure Value
  | .typeof, [value] => .ok (.text (typeName value))
  | .length, [value] => .ok (match value with
    | .text bytes => .integer (utf8Length bytes)
    | .blob bytes => .integer bytes.length
    | .integer _ | .real _ => .integer value.textBytes.length
    | .null => .null)
  | .octetLength, [value] => .ok (match value with
    | .null => .null
    | .text _ | .blob _ | .integer _ | .real _ => .integer value.textBytes.length)
  | .abs, [value] => match value with
    | .integer integer =>
      if integer == -(2 ^ 63) then .error .error else .ok (.integer (if integer < 0 then -integer else integer))
    | .null => .ok .null
    | .real _ | .text _ | .blob _ =>
      let double := value.toReal
      .ok (realValue (if double < 0 then -double else double))
  | .sign, [value] =>
    let number := match value with
      | .text bytes => numericText bytes
      | .null | .integer _ | .real _ | .blob _ => value
    .ok (match number with
      | .integer integer => .integer (if integer < 0 then -1 else if 0 < integer then 1 else 0)
      | .real bits =>
        let double := Float.ofBits bits
        .integer (if double < 0 then -1 else if 0 < double then 1 else 0)
      | .text _ | .blob _ | .null => .null)
  | .zeroblob, [size] =>
    let count := if size.toInt64 < 0 then 0 else size.toInt64
    if zeroblobLimit < count then .error .unmodeled else .ok (.blob (List.replicate count.toNat 0))
  | .nullif collation, [left, right] => .ok (if collation.compare left right == .eq then .null else left)
  | .min collation, first :: rest =>
    .ok (if first.isNull then .null else bestArgument (fun best argument => collation.compare best argument != .lt) first rest)
  | .max collation, first :: rest =>
    .ok (if first.isNull then .null else bestArgument (fun best argument => collation.compare best argument == .lt) first rest)
  | .like, [pattern, string] => likeResult likeDialect pattern string none
  | .like, [pattern, string, escape] => likeResult likeDialect pattern string (some escape)
  | .glob, [pattern, string] => likeResult globDialect pattern string none
  | .lower, [value] => .ok (mapText lowerByte value)
  | .upper, [value] => .ok (mapText upperByte value)
  | .substr, [value, start] => .ok (substrValue value start none)
  | .substr, [value, start, count] => .ok (substrValue value start (some count))
  | .instr, [haystack, needle] => .ok (instrValue haystack needle)
  | .replace, [value, pattern, replacement] => .ok (replaceValue value pattern replacement)
  | .trim side, [value] => .ok (trimValue side value none)
  | .trim side, [value, characters] => .ok (trimValue side value (some characters))
  | .hex, [value] => .ok (hexValue value)
  | .unhex, [value] => .ok (unhexValue value none)
  | .unhex, [value, ignored] => .ok (unhexValue value (some ignored))
  | .quote, [value] => .ok (quoteValue false value)
  | .unistrQuote, [value] => .ok (quoteValue true value)
  | .char, values => .ok (charValue values)
  | .unicode, [value] => .ok (unicodeValue value)
  | .unistr, [value] => match unistrValue value with
    | some result => .ok result
    | none => .error .error
  | .concat, values => .ok (concatValue [] values)
  | .pipes, [left, right] => .ok (if left.isNull || right.isNull then .null else .text (left.textBytes ++ right.textBytes))
  | .concatWs, separator :: values => .ok (if separator.isNull then .null else concatValue separator.textBytes values)
  | .round, [value] => .ok (roundValue value none)
  | .round, [value, digits] => .ok (roundValue value (some digits))
  | .floor, [value] => .ok (roundingValue floorDouble value)
  | .ceil, [value] => .ok (roundingValue ceilDouble value)
  | .trunc, [value] => .ok (roundingValue truncDouble value)
  | .sqrt, [value] => .ok (doubleValue Float.sqrt value)
  | .pi, [] => .ok (realValue piDouble)
  | .degrees, [value] => .ok (doubleValue (· * ((180.0 : Float) / piDouble)) value)
  | .radians, [value] => .ok (doubleValue (· * (piDouble / (180.0 : Float))) value)
  | .mod, [x, y] => .ok (modValue x y)
  | .printf, values => printfValue values
  | .round, _ | .floor, _ | .ceil, _ | .trunc, _ | .sqrt, _ | .pi, _ | .degrees, _ | .radians, _ | .mod, _
  | .typeof, _ | .length, _ | .octetLength, _ | .abs, _ | .sign, _ | .zeroblob, _ | .iif, _ | .nullif _, _
  | .min _, _ | .max _, _ | .like, _ | .glob, _ | .lower, _ | .upper, _ | .substr, _ | .instr, _ | .replace, _
  | .trim _, _ | .hex, _ | .unhex, _ | .quote, _ | .unistrQuote, _ | .unicode, _ | .unistr, _ | .concatWs, _ | .pipes, _ =>
    .ok .null

end Resolved

/-! The truth of a value as a condition, and SQLite's {lit}`AND`, {lit}`OR` and {lit}`NOT` on
values. The evaluation of expressions ({lit}`ExprEval.lean`) computes the three operators with
{lit}`Value.and`, {lit}`Value.or` and {lit}`Value.not`. -/

/-- SQL's three truth values. A {lit}`WHERE` keeps a row only for {lean}`Truth.true`. -/
inductive Truth where
  /-- True. -/
  | true
  /-- False. -/
  | false
  /-- Unknown: the condition is NULL. -/
  | unknown
  deriving Repr, DecidableEq

/-- The truth of a value as a condition: {lean}`Truth.unknown` for NULL, {lean}`Truth.true` for
a value that SQLite reads as true ({name}`Resolved.truthy`), and {lean}`Truth.false` for every
other value. For example, {assert}`(Value.integer 2).truth = .true`. -/
def Value.truth (value : Value) : Truth :=
  if value.isNull then .unknown else if Resolved.truthy value then .true else .false

/-- Three-valued AND: false when one side is false, else unknown when one side is unknown. -/
def Truth.and : Truth → Truth → Truth
  | .false, .false | .false, .true | .false, .unknown | .true, .false | .unknown, .false => .false
  | .unknown, .unknown | .unknown, .true | .true, .unknown => .unknown
  | .true, .true => .true

/-- Three-valued OR: true when one side is true, else unknown when one side is unknown. -/
def Truth.or : Truth → Truth → Truth
  | .true, .true | .true, .false | .true, .unknown | .false, .true | .unknown, .true => .true
  | .unknown, .unknown | .unknown, .false | .false, .unknown => .unknown
  | .false, .false => .false

/-- Three-valued NOT: unknown stays unknown. -/
def Truth.not : Truth → Truth
  | .true => .false
  | .false => .true
  | .unknown => .unknown

/-- SQLite's {lit}`a AND b`: 0 when one side is false, else NULL when one side is NULL, else 1. -/
def Value.and (a b : Value) : Value :=
  if Resolved.falsy a || Resolved.falsy b then Model.truth false else if a.isNull || b.isNull then .null else Model.truth true

/-- SQLite's {lit}`a OR b`: 1 when one side is true, else NULL when one side is NULL, else 0. -/
def Value.or (a b : Value) : Value :=
  if Resolved.truthy a || Resolved.truthy b then Model.truth true else if a.isNull || b.isNull then .null else Model.truth false

/-- SQLite's {lit}`NOT a`: NULL for NULL, else 1 when the value is not true, else 0. -/
def Value.not (value : Value) : Value :=
  if value.isNull then .null else Model.truth (!Resolved.truthy value)

end Belay.Sqlite.Model
