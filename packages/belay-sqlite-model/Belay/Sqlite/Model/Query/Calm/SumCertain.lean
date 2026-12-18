module

import Belay.Sqlite.Model.Query.Eval.Summation
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-!
# The tests of {lit}`SUM` over each order of its inputs

This file gives the decisions that a run reads for {lit}`SUM`, {lit}`AVG` and {lit}`TOTAL` over
each order of the inputs: {lit}`rangeExit` for a list of weights, {lit}`sumOrderTest` for the
overflow, and {lit}`sumStateCertain` and {lit}`sumValueCertain` for one result over each order. It
has no theorems. Their laws are in {lit}`RunningSumExitLaws.lean`, {lit}`SumOrderTestLaws.lean` and
{lit}`SumOrderValuesLaws.lean`.
-/

namespace Belay.Sqlite.Model

/-- The three cases for the arrangements of a list: in no arrangement, in some arrangements but
not all, or in each arrangement a running sum leaves the range. -/
inductive RangeExit where
  /-- No arrangement leaves the range. -/
  | never
  /-- Some arrangement leaves the range, and some arrangement does not. -/
  | sometimes
  /-- Each arrangement leaves the range. -/
  | always
  deriving DecidableEq, Repr

/-- The sum of the positive integers of a list. For example, it is {lit}`3` for
{lit}`[2, -5, 1]`. -/
def positivePart (weights : List Int) : Int := (weights.filter (0 < ·)).sum

/-- The sum of the negative integers of a list. For example, it is {lit}`-5` for
{lit}`[2, -5, 1]`. -/
def negativePart (weights : List Int) : Int := (weights.filter (· < 0)).sum

/-- The test. For bounds {lit}`low` and {lit}`high`, a start and a list of weights, it gives:
- {name}`RangeExit.always` when the start plus the sum of the weights is outside the range;
- else {name}`RangeExit.never` when the start plus the {name}`negativePart` is at least
  {lit}`low` and the start plus the {name}`positivePart` is at most {lit}`high`;
- else {name}`RangeExit.sometimes`.

For example, over the range of 64-bit integers from zero, the weights
{lit}`[9223372036854775807, 1, -1]` give {name}`RangeExit.sometimes`. -/
def rangeExit (low high start : Int) (weights : List Int) : RangeExit :=
  if low ≤ start + weights.sum ∧ start + weights.sum ≤ high then
    if low ≤ start + negativePart weights ∧ start + positivePart weights ≤ high then .never
    else .sometimes
  else .always

/-- The integer that a value adds to the exact sum of {lit}`SUM`: the integer of
{name}`Value.sumInput?`, or zero for NULL and for a value that converts to a double. A zero weight
does not change a running sum, so NULL has the effect of an input that {lit}`SUM` skips. -/
def Value.sumWeight (value : Value) : Int :=
  match value.sumInput? with
  | some (.integer number) => number
  | some (.double _) | none => 0

/-- Whether a value keeps {lit}`SUM` exact: NULL, or a value that {name}`Value.sumInput?` converts
to an integer. A REAL, a BLOB and TEXT that does not read as an integer convert to a double. -/
def Value.sumIntegerClass (value : Value) : Bool :=
  match value.sumInput? with
  | some (.double _) => false
  | some (.integer _) | none => true

/-- The exact test for the overflow of {lit}`SUM` over each order of its inputs:
- {name}`RangeExit.never` when some input converts to a double: {lit}`SUM` is then approximate and
  never fails;
- else {lean}`(none : Option RangeExit)` when the {name}`Value.sumWeight` of some input is outside
  the signed 64-bit range: the test does not decide this case;
- else {name}`rangeExit` over the 64-bit range from zero, with the {name}`Value.sumWeight` of each
  input.

For example, the inputs {lit}`9223372036854775807, 1, -1` give {name}`RangeExit.sometimes`, and
the inputs {lit}`2^64, -(2^64)` give {lean}`(none : Option RangeExit)`. When the test gives a case,
the case describes the orders of the inputs ({lit}`sumOrderTest_describes`). -/
def sumOrderTest (values : List Value) : Option RangeExit :=
  if values.all Value.sumIntegerClass then
    if values.all fun value => fitsInt64Range value.sumWeight then
      some (rangeExit int64Minimum int64Maximum 0 (values.map Value.sumWeight))
    else none
  else some .never

/-- A sufficient test that {lit}`SUM`, {lit}`AVG` and {lit}`TOTAL` reach one state over each order
of the values: each value is NULL or converts to an integer, and {name}`sumOrderTest` gives
{name}`RangeExit.never`. For example, it is true for {lit}`1, 2, 3`, and false for
{lit}`9223372036854775807, 1, -1` and for a list with a REAL. A false result does not decide: one
REAL alone has one order, but the test is false. -/
def sumStateCertain (values : List Value) : Bool :=
  values.all Value.sumIntegerClass && sumOrderTest values == some .never

/-- A sufficient test that {lit}`SUM` gives one value over each order of the values: the state is
certain
({name}`sumStateCertain`), or {name}`sumOrderTest` gives {name}`RangeExit.always`, so that each
order fails and the value of {lit}`SUM` is NULL. Whether the call fails is not part of the value:
{lit}`Resolved.Aggregate.fails` reports it. A false result does not decide, as for
{name}`sumStateCertain`. -/
def sumValueCertain (values : List Value) : Bool :=
  sumStateCertain values || sumOrderTest values == some .always

end Belay.Sqlite.Model
