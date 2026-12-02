import Belay.Sqlite.Model.Queries.Evaluation.QueryEval
import Belay.Sqlite.Model.Queries.Evaluation.SumCertain
import Belay.Sqlite.Model.Certificates.Arrange

set_option doc.verso true

/-!
# The certainty decisions of the readers and the calls of a group

These Boolean functions are sufficient tests, for the rows of one group, that each valid choice of
a reader of one row or of an aggregate call gives the same value (ADR 0035, D2, P4, P5): a true
result gives one value, and a false result leaves the question open. They are plain functions
with no law. The certainty tests of the steps ({lit}`CertaintyTest.readerStep`,
{lit}`callTest`) have these functions as their tests, and their laws are in the files of the
steps. So a run reads the decisions without the proofs of the steps.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Certificates

/-- Whether {lit}`value` is a least value of {lit}`values` under {lit}`cmp`: it is not NULL, and
{lit}`cmp` puts it at or before each value of {lit}`values` that is not NULL. -/
def isLeastOf (cmp : Value → Value → Ordering) (values : List Value) (value : Value) : Bool :=
  !value.isNull && values.all fun other => other.isNull || (cmp value other).isLE

/-- Whether each least value of the list ({name}`isLeastOf`) is the {name}`extremum`. Under an
oriented, transitive comparison ({name}`Std.TransCmp`), the test is true exactly when the
extremum class has one member (the next theorem gives one direction); for another
comparison the class can be empty while the test is true. Two values that differ but compare
equal make the test false only when they are least values, such as {lit}`'a'` and {lit}`'A'`
under {lit}`NOCASE` as the minimum. -/
def extremumCertain (cmp : Value → Value → Ordering) (values : List Value) : Bool :=
  values.all fun value =>
    !isLeastOf cmp values value || value == extremum (fun a b => cmp a b == .lt) values

/-- Whether a reader of one row gives one value on the rows {lit}`rows`: the value that
{lit}`read` gives on each row is the value on the row of the evaluator ({lit}`fallback`). It
is the test of {lit}`CertaintyTest.readerStep`. -/
def readerCertain {α β : Type} [BEq β] (fallback : List α → α) (read : α → β) (rows : List α) :
    Bool :=
  rows.all fun row => read row == read (fallback rows)

/-- Whether the items that a call keeps are equal on all rows: {lit}`item` of each row, without
the items for which {lit}`keep` is false, are equal ({name}`Step.allEqual`). Then each
arrangement of the rows gives the same list of kept items. It is the test of
{lit}`arrangedCallTest`. -/
def keptEqual {K : Type} [BEq K] (item : List Value → K) (keep : K → Bool)
    (rows : List (List Value)) : Bool :=
  Step.allEqual (rows.filterMap fun row => Option.guard keep (item row))

/-- A sufficient test that an aggregate call gives one value on the rows of a group, for each
valid choice. A false result leaves the question open: for example, {lit}`sum` over the REAL
values {lit}`1.0` and {lit}`2.0` gives {lit}`3.0` in each order, but the test is false. The test
for each call:
- {lit}`count(*)` and {lit}`count(x)`: true;
- {lit}`min` and {lit}`max`: the extremum class of the operand values has one member
  ({name}`extremumCertain`);
- {lit}`sum`: the operand values that are not NULL are equal ({name}`keptEqual`), or
  {name}`sumValueCertain` is true on the operand values;
- {lit}`avg` and {lit}`total`: the same, with {name}`sumStateCertain`;
- each other call: the items that the call reads are equal on all rows that it reads.
  {lit}`group_concat` skips a NULL operand, and {lit}`json_group_object` skips a NULL label.

It is the test of {lit}`callTest`. -/
def callCertain (context : EvalContext) : Aggregate → List (List Value) → Bool
  | .countRows => fun _ => true
  | .count _ => fun _ => true
  | .min operand collation => fun rows =>
    extremumCertain collation.compare (rows.map (operand.eval context))
  | .max operand collation => fun rows =>
    extremumCertain (fun a b => collation.compare b a) (rows.map (operand.eval context))
  | .sum operand => fun rows => keptEqual (operand.eval context) (!·.isNull) rows ||
    sumValueCertain (rows.map (operand.eval context))
  | .avg operand => fun rows => keptEqual (operand.eval context) (!·.isNull) rows ||
    sumStateCertain (rows.map (operand.eval context))
  | .total operand => fun rows => keptEqual (operand.eval context) (!·.isNull) rows ||
    sumStateCertain (rows.map (operand.eval context))
  | .jsonGroupArray operand _ =>
    keptEqual (fun row => (operand.eval context row, operand.givesJson context row)) fun _ => true
  | .jsonGroupObject label value _ =>
    keptEqual (fun row => (label.eval context row, value.eval context row,
      value.givesJson context row)) fun item => (Json.valueText item.1).isSome
  | .groupConcat operand separator =>
    keptEqual (fun row => (operand.eval context row, separator.map (·.eval context row)))
      fun item => !item.1.isNull

end Belay.Sqlite.Model.Resolved
