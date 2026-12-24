module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Eval.NestedQuery
import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

/-! Query readiness reports statement errors before the executor constructs an outcome. -/

namespace Belay.Sqlite.Model

/-- The runtime failures specific to adding a generated column. -/
inductive GeneratedFailure where
  /-- A STORED column would need to rewrite existing rows. -/
  | stored
  /-- The computed value of a required column is NULL. -/
  | notNull
  /-- The computed storage class is invalid in a STRICT table. -/
  | strictType
  /-- A CHECK of the added column fails. -/
  | check
  deriving Repr, DecidableEq

/-- A modeled statement error. For example, {lean}`ExecutionError.noActiveTransaction`
reports COMMIT or ROLLBACK without an open transaction. -/
inductive ExecutionError where
  /-- The execution semantics does not model this statement against this database:
  a definition outside the modeled subset, or a write to a position without a
  table. {lit}`resolve` gives no such statement for a conforming database. -/
  | unmodeled
  /-- SQLite refused to prepare the statement; resolution decided the error. -/
  | prepare (error : PrepareError)
  /-- BEGIN encounters an open transaction. -/
  | transactionAlreadyActive
  /-- COMMIT or ROLLBACK encounters no open transaction. -/
  | noActiveTransaction
  /-- A literal write violates a NOT NULL or unique-key constraint, with ABORT: the
  statement's changes are undone. -/
  | constraintViolation
  /-- A row of INSERT violates a NOT NULL or unique-key constraint with FAIL: the
  statement stops and keeps the changes of its earlier rows. -/
  | constraintFail
  /-- A row of INSERT violates a NOT NULL or unique-key constraint with ROLLBACK: the
  statement fails and the open transaction is rolled back. -/
  | constraintRollback
  /-- An automatic rowid would exceed the largest signed 64-bit integer.
  SQLite reports {lit}`SQLITE_FULL` and rolls back an open write transaction. -/
  | databaseFull
  /-- A query's {lit}`SUM` overflows the 64-bit integers: SQLite's {lit}`integer overflow`,
  reported while the statement runs. -/
  | integerOverflow
  /-- A value for a rowid alias that is not an integer after INTEGER affinity, a NULL
  assigned to it by UPDATE, or a value bound to {lit}`LIMIT ?` or {lit}`OFFSET ?` of a query that
  is not an integer ({lit}`Query.bindWindow`): SQLite's {lit}`datatype mismatch`
  ({lit}`SQLITE_MISMATCH`), reported while the statement runs. -/
  | datatypeMismatch
  /-- A JSON function of a query fails: SQLite's {lit}`malformed JSON` or
  {lit}`bad JSON path`, reported while the statement runs. -/
  | functionError
  /-- ADD COLUMN would give existing rows NULL in a NOT NULL column: primary code 1, while the
  statement runs; an empty table permits the addition. -/
  | nullColumnDefault
  /-- ADD COLUMN with a nonconstant default ({lit}`CatalogColumn.nonConstantDefault`) on a table with
  rows: SQLite's {lit}`Cannot add a column with non-constant default`, reported while the
  statement runs with primary code 1; an empty table permits the addition. -/
  | nonConstantColumnDefault
  /-- ADD COLUMN whose CHECK constraint an existing row with the new column's default fails:
  SQLite's {lit}`CHECK constraint failed`, with primary code 1 while the statement runs, not as a
  constraint error; an empty table permits the addition (ADR 0014, slice 4). -/
  | checkColumnDefault
  /-- A generated ADD COLUMN failed before publishing the schema. -/
  | generatedColumn (failure : GeneratedFailure)
  /-- ADD COLUMN of a {lit}`REFERENCES` column with a default other than a literal NULL, foreign
  keys on, on a table with rows: SQLite's {lit}`Cannot add a REFERENCES column with non-NULL
  default value`, with primary code 1, even when a parent row matches. An empty table permits it. -/
  | referenceColumnDefault
  deriving Repr, DecidableEq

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

/-- The {lit}`RETURNING` expressions of a write. -/
def returningExpressions (returning : List (Resolved.Expr × String)) : List Resolved.Expr :=
  returning.map (·.1)

/-- Whether an INSERT with {lit}`ON CONFLICT` clauses is ready: no clause and no
{lit}`RETURNING` expression has a fallible call. -/
def upsertJsonReady (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String)) :
    Bool :=
  !(clauses.flatMap Resolved.ConflictClause.expressions ++ returningExpressions returning).any
    (·.any Resolved.Expr.isFallibleCall)

/-! The readiness check of a query (ADR 0035, D6): before the model gives an output for a query,
the check says whether no valid certificate fails, each valid certificate fails with one error,
or the model does not decide the query. The check reads the faults of the source rows and of the
default run, the mismatch, and the exact overflow test of each {lit}`SUM` call. -/

namespace Resolved

/-- The answer of the readiness check of a query ({lit}`Query.readiness`, ADR 0035, D6):
- {lit}`noneFails`: no valid certificate of the query fails;
- {lit}`fails error`: each valid certificate fails, and the error of each run is {lit}`error`;
- {lit}`refused`: the check does not decide the query, and the model does not describe it. -/
inductive Readiness where
  /-- No valid certificate fails. -/
  | noneFails
  /-- Each valid certificate fails with this error. -/
  | fails (error : ExecutionError)
  /-- The check does not decide. -/
  | refused
  deriving Repr, DecidableEq

/-- The error of a run, in the order of the statement effect:
{lean}`ExecutionError.datatypeMismatch` for a mismatch, else {lean}`ExecutionError.integerOverflow`
for an overflow, else {lean}`ExecutionError.functionError` for the fault {lean}`Fault.must`, else
{lean}`(none : Option ExecutionError)`. -/
def QueryRun.error (run : QueryRun) : Option ExecutionError :=
  if run.mismatch then some .datatypeMismatch
  else if run.overflow then some .integerOverflow
  else if run.fault == .must then some .functionError else none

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

/-- The readiness check of a query over its source rows {lit}`source` with the run {lit}`run`,
which the callers give as the run with the default certificate ({name}`Query.run`):
- {name}`Readiness.refused` when the fault of the source rows is not {lean}`Fault.none`, or the
  fault of the run is {lean}`Fault.may`;
- else {lean}`Readiness.fails .datatypeMismatch` when the run is a mismatch;
- else, by the overflow for each valid certificate ({name}`Query.overflowOn`):
  {lean}`Readiness.fails .integerOverflow` when each overflows;
  {lean}`Readiness.fails .functionError` when none overflows and the fault is {lean}`Fault.must`;
  {name}`Readiness.noneFails` when none overflows and the fault is {lean}`Fault.none`;
  {name}`Readiness.refused` when the overflow depends on the certificate. -/
def Query.readinessWith (context : EvalContext) (query : Query) (source : SourceRows)
    (run : QueryRun) : Readiness :=
  if source.fault != .none || run.fault == .may then .refused
  else if run.mismatch then .fails .datatypeMismatch
  else match query.overflowOn context source.rows with
    | some true => .fails .integerOverflow
    | some false => if run.fault == .must then .fails .functionError else .noneFails
    | none => .refused

/-- The readiness check of a query over its source rows: {name}`Query.readinessWith` with the run
with the default certificate ({name}`Query.run`). -/
def Query.readinessOn (context : EvalContext) (query : Query) (source : SourceRows) : Readiness :=
  query.readinessWith context source (query.run context source.rows)

/-- The readiness check of a query over a database (ADR 0035, D6): {name}`Query.readinessOn` of
the source rows that {name}`Query.source` gives, or {name}`Readiness.refused` when it gives none.
For example, {lit}`SELECT sum(c) FROM t` over the values {lit}`9223372036854775807, 1, -1` is
refused, because only some orders overflow, and over the values {lit}`9223372036854775807, 1` it
fails with {lean}`ExecutionError.integerOverflow`. Use {lean}`(none : Option Database)` for the
initial database outside a two-state observation. -/
def Query.readiness (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database := none) : Readiness :=
  match query.source context database initial with
  | none => .refused
  | some source => query.readinessOn context source

/-- Whether the meaning of one query block covers a query statement at this revision (ADR 0035,
D11, slice 2): the statement has no subqueries, its query is not compound, and no source of the
query is a derived source. -/
def Query.coveredWith (query : Query) (subqueries : List Query) : Bool :=
  subqueries.isEmpty && query.compound.isNone && query.sources.all (!·.source.isSubquery)

/-- The support check of a query statement with its subqueries, in its context, from the source
rows and the run of the query ({lit}`Query.runOn`):
- its subqueries (those that are no term of a compound) have no fallible call
  ({name}`subqueriesPlain`);
- when the query has source rows, the readiness check ({name}`Query.readinessWith`) does not
  refuse, and the meaning covers the statement ({name}`Query.coveredWith`) or the readers that
  the meaning does not cover do not refuse the DISTINCT of the run ({name}`Query.refusesDistinct`).
  So a statement that the meaning does not cover keeps the refusal of an uncertain DISTINCT
  (ADR 0035, D11). A query without source rows passes, and its output is unmodeled. -/
def Query.readyWith (query : Query) (subqueries : List Query) (context : EvalContext)
    (ran : Option (SourceRows × QueryRun)) : Bool :=
  subqueriesPlain (query.nestedSubqueries subqueries) &&
    ran.all fun (source, run) => query.readinessWith context source run != .refused &&
      (query.coveredWith subqueries || !query.refusesDistinct context source.rows run)

end Resolved

end Belay.Sqlite.Model
