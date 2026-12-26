module

public import Belay.Sqlite.Model.Values.Core.Names
public import Belay.Sqlite.Model.Values.Core.Comparison

public section

set_option doc.verso true

/-! Bounds for signed SQLite integers. -/

namespace Belay.Sqlite.Model

/-- The least 64-bit signed integer. -/
def int64Minimum : Int := -(2 ^ 63)

/-- The greatest 64-bit signed integer. -/
def int64Maximum : Int := 2 ^ 63 - 1

/-! SQLite numeric conversion primitives. -/

/-- SQLite's {lit}`sqlite3RealToI64`: a double to a 64-bit integer, saturated at the
limits and truncated toward zero. A NaN passes both limit tests and gives the smallest
64-bit integer, as the conversion instruction of x86-64 does; SQLite stores no NaN, so
only an intermediate value can be one. -/
def realToI64 (value : Float) : Int :=
  if value < -9223372036854774784.0 then -(2 ^ 63)
  else if value > 9223372036854774784.0 then 2 ^ 63 - 1
  else if value.isNaN then -(2 ^ 63)
  else if value < 0 then -((-value).toUInt64.toNat : Int)
  else (value.toUInt64.toNat : Int)

/-! SQLite storage affinity conversions. -/

/-- The bits of the double {lit}`-0.0`. -/
def negativeZeroBits : UInt64 := 0x8000000000000000

/-- A REAL's bits with {lit}`-0.0` replaced by {lit}`+0.0`; every other value keeps its bits. -/
def positiveZero (bits : UInt64) : UInt64 := if bits == negativeZeroBits then 0 else bits

/-- The 64-bit integer of a REAL for {lit}`sqlite3VdbeIntegerAffinity`: the integer when the
double converts to a 64-bit integer and back without change and the integer is neither
the least nor the greatest 64-bit integer. Check exact equality with
{name}`Value.compare` before accepting the conversion, so comparison
proofs need no axiom about native floating point. Otherwise return none. -/
def wholeReal (bits : UInt64) : Option Int :=
  let whole := realToI64 (Float.ofBits bits)
  if Float.ofBits bits == Float.ofInt whole && int64Minimum < whole && whole < int64Maximum &&
      Value.compare (.real bits) (.integer whole) == .eq then some whole
  else none

/-- SQLite's {lit}`sqlite3VdbeIntegerAffinity` on a REAL: the integer of {name}`wholeReal`
when there is one, otherwise the REAL with the same bits, which are not NaN because they
are a REAL's. For example, the REAL {lit}`5.0` becomes the integer {lit}`5`. -/
def integerAffinity (bits : UInt64) : Value :=
  match wholeReal bits with
  | some whole => .integer whole
  | none => .real bits

/-- The read of a stored value from a REAL column ({lit}`OP_RealAffinity`): an integer
becomes its double, and every REAL result goes through {name}`positiveZero`; NULL, TEXT
and BLOB stay. No result is NaN: the double of an integer is a number, and a REAL keeps
its bits up to the sign of zero. -/
def realRead : Value → Value
  | .integer whole => .real (positiveZero (Float.ofInt whole).toBits)
  | .real bits => .real (positiveZero bits)
  | value@(.null) | value@(.text _) | value@(.blob _) => value

/-! Resolved comparison, arithmetic and compound query operators. -/

/-- A comparison operator of SQL: the six that give NULL for a NULL operand, and
{lit}`IS` and {lit}`IS NOT`, which treat two NULLs as equal (R-24731-45773). -/
inductive Comparison where
  /-- {lit}`=` or {lit}`==`. -/
  | eq
  /-- {lit}`<>` or {lit}`!=`. -/
  | ne
  /-- {lit}`<`. -/
  | lt
  /-- {lit}`<=`. -/
  | le
  /-- {lit}`>`. -/
  | gt
  /-- {lit}`>=`. -/
  | ge
  /-- {lit}`IS`. -/
  | is
  /-- {lit}`IS NOT`. -/
  | isNot
  deriving Repr, DecidableEq

/-- An arithmetic operator of SQL. -/
inductive ArithmeticOperator where
  /-- {lit}`+`. -/
  | add
  /-- {lit}`-`. -/
  | subtract
  /-- {lit}`*`. -/
  | multiply
  /-- {lit}`/`. -/
  | divide
  /-- {lit}`%`. -/
  | remainder
  deriving Repr, DecidableEq

/-- The operator between two {lit}`SELECT` terms of a compound {lit}`SELECT` (ADR 0019, D3). All
four have the same precedence and apply from left to right. -/
inductive CompoundOperator where
  /-- {lit}`UNION ALL`: the left rows, then the right rows. -/
  | unionAll
  /-- {lit}`UNION`: the distinct rows of both sides. -/
  | union
  /-- {lit}`INTERSECT`: the distinct left rows that equal a right row. -/
  | intersect
  /-- {lit}`EXCEPT`: the distinct left rows that equal no right row. -/
  | except
  deriving Repr, DecidableEq

/-! The comparison and arithmetic operators of SQL, without their rules. The syntax and
the resolved forms name operators; the rules are in {lit}`Comparison` and
{lit}`Arithmetic`. Keeping the operators apart means a change of a rule does not
rebuild the syntax and the catalog. -/

/-- The keywords of a compound operator, as SQLite writes them in its messages. -/
def CompoundOperator.keywords : CompoundOperator → String
  | .unionAll => "UNION ALL"
  | .union => "UNION"
  | .intersect => "INTERSECT"
  | .except => "EXCEPT"

end Belay.Sqlite.Model
