module

public import BelaySqliteDomain.Read.NestedQuery
public import BelaySqliteDomain.Resolution.Exec

@[expose] public section

set_option doc.verso true

/-! Order-sensitive arithmetic and the boundaries of one query block. -/

namespace Belay.Sqlite.Model

namespace Resolved

/-- Whether no expression of the subqueries of a statement has a fallible call
({name}`Resolved.Expr.isFallibleCall`): SQLite may evaluate a subquery for rows that the model
does not reach, so the model does not describe a failure inside one. -/
def subqueriesPlain (subqueries : List Resolved.Query) : Bool :=
  subqueries.all (·.expressions.all (!·.any Resolved.Expr.isFallibleCall))

/-- The subqueries of a statement's query without the terms of its compound
({name}`Resolved.Compound.terms`): SQLite runs each term of the statement's compound once, as a
query, and the compound describes their failures ({lit}`Compound.ending`). Every subquery for
a query that is not a compound. -/
def Query.nestedSubqueries (query : Resolved.Query) (subqueries : List Resolved.Query) : List Resolved.Query :=
  match query.compound with
  | none => subqueries
  | some compound => (subqueries.zipIdx.filter fun (_, index) => !compound.terms.contains index).map (·.1)

end Resolved

/-!
# The tests of {lit}`SUM` over each order of its inputs

This file gives the decisions that a run reads for {lit}`SUM`, {lit}`AVG` and {lit}`TOTAL` over
each order of the inputs: {lit}`rangeExit` for a list of weights, {lit}`sumOrderTest` for the
overflow, and {lit}`sumStateCertain` and {lit}`sumValueCertain` for one result over each order. It
has no theorems. Their laws are in {lit}`RunningSumLaws.lean` and {lit}`SumOrderLaws.lean`.
-/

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

namespace Resolved

/-- The overflow case of an aggregate call over the rows of one group, over each arrangement of
the rows: the exact test ({name}`sumOrderTest`) of the operand values for {lit}`SUM`, and
{name}`RangeExit.never` for each other call, which never fails ({name}`Aggregate.fails`). -/
def Aggregate.overflowExit (context : EvalContext) (group : List (List Value)) :
    Aggregate → Option RangeExit
  | .sum operand => sumOrderTest (group.map (operand.eval context))
  | .countRows | .count _ | .min .. | .max .. | .avg _ | .jsonGroupArray .. | .jsonGroupObject ..
  | .groupConcat .. | .total _ => some .never

/-- The overflow cases ({name}`Aggregate.overflowExit`) of the calls that {name}`Query.fails`
reads over one group: the calls of {name}`Query.aggregates` and of the aggregate result
columns. -/
def Query.overflowExits (context : EvalContext) (query : Query) (group : List (List Value)) :
    List (Option RangeExit) :=
  query.aggregates.map (·.overflowExit context group) ++
    query.columns.filterMap fun
      | .aggregate call => some (call.overflowExit context group)
      | .scalar _ => none

/-- Whether an aggregate call is a {lit}`SUM` call. For example,
{lean}`(Aggregate.sum (.column 0)).isSum` is true and {lean}`Aggregate.countRows.isSum` is false. -/
def Aggregate.isSum : Aggregate → Bool
  | .sum _ => true
  | .countRows | .count _ | .min .. | .max .. | .avg _ | .jsonGroupArray .. | .jsonGroupObject ..
  | .groupConcat .. | .total _ => false

/-- Whether no call that {name}`Query.overflowExits` reads is a {lit}`SUM` call: no call of
{name}`Query.aggregates` and no aggregate result column is a {lit}`SUM` call
({name}`Aggregate.isSum`). A query that is not an aggregate query can still have such a call in its
fields; the test reads the fields only. -/
def Query.sumFree (query : Query) : Bool :=
  query.aggregates.all (!·.isSum) &&
    query.columns.all fun
      | .aggregate call => !call.isSum
      | .scalar _ => true

/-- The overflow of a query that is not compound over its source rows ({name}`Query.fails`), for
each valid arrangement of the calls:
- {lean}`some false` for a query that is not an aggregate query, or that has {lit}`LIMIT 0`;
- else {lean}`some true` when some call over some group overflows in each arrangement
  ({name}`RangeExit.always`);
- else {lean}`some false` when each call over each group overflows in no arrangement;
- else {lean}`(none : Option Bool)`: the overflow depends on the arrangement, or the test does
  not decide it. -/
def Query.overflowOutcome (context : EvalContext) (query : Query) (rows : List (List Value)) :
    Option Bool :=
  if query.aggregate && query.limit != some 0 then
    let exits := (queryGroups context query (filtered context query rows)).flatMap
      (query.overflowExits context)
    if exits.contains (some RangeExit.always) then some true
    else if exits.all (· == some RangeExit.never) then some false else none
  else some false

/-- The overflow of the run of a query over its source rows ({name}`Query.run`), for each valid
certificate: the overflow of the default run for a compound query, whose overflow reads no
certificate; {lean}`some false` when the window does not bind; else
{name}`Query.overflowOutcome` of the bound query ({name}`Query.bindWindow`). -/
def Query.overflowOn (context : EvalContext) (query : Query) (rows : List (List Value)) :
    Option Bool :=
  match query.compound with
  | some _ => some (query.run context rows).overflow
  | none => match query.bindWindow context.parameters with
    | none => some false
    | some bound => bound.overflowOutcome context rows

/-!
# The kind of a source of a query block

The meaning of one query block covers a query whose sources are no derived source. This section gives
the test of that kind ({lit}`Source.isSubquery`). It has no theorems, so the readiness check can
read it without the laws of the bag of the source rows.
-/

/-- Whether the source is a derived source ({name}`Source.subquery`). -/
def Source.isSubquery : Source → Bool
  | .subquery .. => true
  | .table _ | .initialTable _ | .each .. | .pragma _ => false

/-- Whether the meaning of one query block covers a query statement at this revision (ADR 0035,
D11, slice 2): the statement has no subqueries, its query is not compound, and no source of the
query is a derived source. -/
def Query.coveredWith (query : Query) (subqueries : List Query) : Bool :=
  subqueries.isEmpty && query.compound.isNone && query.sources.all (!·.source.isSubquery)

end Resolved
end Belay.Sqlite.Model
