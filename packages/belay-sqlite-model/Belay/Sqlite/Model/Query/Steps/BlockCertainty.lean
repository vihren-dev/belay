module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Certificates.Exec
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Calm.QueryReadiness
import Belay.Sqlite.Model.Query.Eval.PossibleSources
import Belay.Sqlite.Model.Query.Eval.QueryOperations
import Belay.Sqlite.Model.Query.Eval.QueryOutputs

public section

set_option doc.verso true

/-!
# Valid certificates of one query block

A certificate ({name}`Belay.Sqlite.Model.Resolved.BlockCertificate`) is valid for a query, a
context and source rows when each of its choices is one that its step permits on the input that
the step gets in the run of the certificate: an arrangement is a permutation of the list that the
step gets, a member is in its class, and a row is a row of its group. The input of a later step
depends on the earlier choices, so the check follows the run. Each key must name a group of the
run, or a call, a column or a term of the query that can read the choice. The check does not
require that the run reads each entry: for example, a valid row entry of a scalar column has no
effect when {lit}`HAVING` removes its group.
-/

namespace Belay.Sqlite.Model.Resolved

/-- Whether {lit}`value` is a member of the extremum class of a {lit}`min` or {lit}`max` call over
the rows of a group: a value of the operand on a row of the group that is not NULL and compares
equal to the result of the call under the call's collation. Every other call has no such class. -/
def Aggregate.extremumMember (context : EvalContext) (group : List (List Value)) (value : Value) :
    Aggregate → Bool
  | call@(.min operand collation) | call@(.max operand collation) =>
    !value.isNull && collation.compare value (call.eval context group) == .eq &&
      (group.map (operand.eval context)).contains value
  | .countRows | .count _ | .sum _ | .avg _ | .jsonGroupArray .. | .jsonGroupObject ..
  | .groupConcat .. | .total _ => false

/-- Whether a choice of a call over the rows of a group is valid: its arrangement is a permutation
of the rows, and its member is in the extremum class of the call
({name}`Aggregate.extremumMember`). Absent parts are valid. -/
def CallChoice.valid (context : EvalContext) (group : List (List Value)) (call : Aggregate)
    (choice : CallChoice) : Bool :=
  choice.rows.all (·.isPerm group) && choice.member.all (call.extremumMember context group ·)

/-- Whether the column at position {lit}`index` is a scalar result column. -/
def Query.scalarColumnAt (query : Query) (index : Nat) : Bool :=
  match query.columns[index]? with
  | some (.scalar _) => true
  | some (.aggregate _) | none => false

/-- The call of the aggregate result column at position {lit}`index`, or
{lean}`(none : Option Aggregate)` for a scalar column or a position without a column. -/
def Query.aggregateColumnAt (query : Query) (index : Nat) : Option Aggregate :=
  match query.columns[index]? with
  | some (.aggregate call) => some call
  | some (.scalar _) | none => none

/-- Whether the {lit}`ORDER BY` term at position {lit}`index` has an expression key. -/
def Query.expressionTermAt (query : Query) (index : Nat) : Bool :=
  match query.orderBy[index]? with
  | some { key := .expression _, .. } => true
  | some { key := .output _, .. } | none => false

/-- Whether the choices of a group of an aggregate query are valid for the group:
- each call entry names a call of {name}`Query.aggregates`, and its choice is valid
  ({name}`CallChoice.valid`);
- each column entry names an aggregate result column ({name}`Query.aggregateColumnAt`), and its
  choice is valid for its call;
- each row of a column entry is a row of the group, for a scalar result column
  ({name}`Query.scalarColumnAt`);
- the row of {lit}`HAVING` is a row of the group, for a query with {lit}`HAVING`;
- each row of an {lit}`ORDER BY` entry is a row of the group, for a term with an expression key
  ({name}`Query.expressionTermAt`). -/
def GroupCertificate.valid (context : EvalContext) (query : Query) (group : List (List Value))
    (choice : GroupCertificate) : Bool :=
  choice.calls.all (fun (call, callChoice) =>
      query.aggregates.contains call && callChoice.valid context group call) &&
    choice.columns.all (fun (index, callChoice) =>
      (query.aggregateColumnAt index).any (callChoice.valid context group ·)) &&
    choice.columnRows.all (fun (index, row) => query.scalarColumnAt index && group.contains row) &&
    choice.havingRow.all (fun row => query.having.isSome && group.contains row) &&
    choice.orderRows.all (fun (index, row) => query.expressionTermAt index && group.contains row)

/-- Whether a certificate is valid for a query over its source rows, decided along the run of the
certificate:
- each group entry names a group of the run of an aggregate query that is not compound
  ({name}`queryGroups` of the rows that {lit}`WHERE` keeps), and its choices are valid for the
  group ({name}`GroupCertificate.valid`);
- the arrangement before {lit}`DISTINCT`, if present, belongs to a {lit}`SELECT DISTINCT` that is
  not compound, and it is a permutation of the records of the run ({name}`records`);
- each arrangement of tie groups is a permutation of a tie group of the sorted records of the run
  ({name}`Query.uniqueRecords`, {name}`Query.recordOrder`). -/
def BlockCertificate.valid (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) : Bool :=
  let kept := filtered context query rows
  let groups :=
    if query.aggregate && query.compound.isNone then queryGroups context query kept else []
  let sorted := Bags.stableSort query.recordOrder (query.uniqueRecords context rows certificate)
  certificate.groups.all (fun (group, choice) =>
      groups.contains group && choice.valid context query group) &&
    certificate.distinct.all (fun arranged => query.compound.isNone && query.distinct.isSome &&
      arranged.isPerm (records context query kept certificate)) &&
    certificate.ties.all fun arranged =>
      (Bags.Ranked.tieGroups (Bags.Ranked.ties query.recordOrder) sorted).any (arranged.isPerm ·)

/-!
# The certainty decisions of the readers and the calls of a group

These Boolean functions are sufficient tests, for the rows of one group, that each valid choice of
a reader of one row or of an aggregate call gives the same value (ADR 0035, D2, P4, P5): a true
result gives one value, and a false result leaves the question open. The call and reader laws
connect these decisions to their bag relations.
-/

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
{lit}`read` gives on each row is the value on the row of the evaluator ({lit}`fallback`). -/
def readerCertain {α β : Type} [BEq β] (fallback : List α → α) (read : α → β) (rows : List α) :
    Bool :=
  rows.all fun row => read row == read (fallback rows)

/-- Whether the items that a call keeps are equal on all rows: {lit}`item` of each row, without
the items for which {lit}`keep` is false, are equal ({name}`allEqual`). Then each
arrangement of the rows gives the same list of kept items. -/
def keptEqual {K : Type} [BEq K] (item : List Value → K) (keep : K → Bool)
    (rows : List (List Value)) : Bool :=
  allEqual (rows.filterMap fun row => Option.guard keep (item row))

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

A failed test leaves the permitted values open. -/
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

/-!
# The certainty decisions of a group and of the records of a query

Each test examines the rows that WHERE keeps. When every aggregate call and reader is certain,
each valid certificate gives the same records.
-/

/-- The rows of one group, in the order of the evaluator. -/
abbrev GroupRows := List (List Value)

/-- The calls of a group: the calls of {lit}`Query.aggregates`, each call once. Equal calls have
one choice, as the certificate of a group keys a call choice by the call. -/
def Query.groupCalls (query : Query) : List Aggregate := query.aggregates.eraseDups

/-- The context in which the readers of a group read: the context with the value of each call of
{lit}`Query.aggregates`, which {lit}`values` gives in the order of {name}`Query.groupCalls`. -/
def Query.readersContext (context : EvalContext) (query : Query) (values : List Value) :
    EvalContext :=
  { context with aggregates := query.aggregates.map fun call =>
      ((query.groupCalls.zip values).lookup call).getD .null }

/-- The row of the evaluator for the scalar result column at position {lit}`index`: the first
row of the group for a column of {lit}`Query.firstRowColumns`, else the row of the group
({name}`Query.groupRow`). -/
def Query.columnFallback (context : EvalContext) (query : Query) (index : Nat)
    (group : GroupRows) : List Value :=
  if query.firstRowColumns.contains index then group.headD [] else query.groupRow context group

/-- Whether the result column {lit}`column` at a position reads one value on the rows of a group
in the context {lit}`readers`: the reader of a scalar column ({name}`readerCertain`), or the
call of an aggregate column ({name}`callCertain`). -/
def columnCertain (context : EvalContext) (query : Query) (readers : EvalContext) :
    Output × Nat → GroupRows → Bool
  | (.scalar expression, index) =>
    readerCertain (query.columnFallback context index) (expression.eval readers ·)
  | (.aggregate call, _) => callCertain context call

/-- Whether the {lit}`ORDER BY` term at a position reads one value on the rows of a group: the
reader of an expression key, and true for a key that names a result column. -/
def termCertain (context : EvalContext) (query : Query) (readers : EvalContext) :
    SortTerm × Nat → GroupRows → Bool
  | ({ key := .expression expression, .. }, _) =>
    readerCertain (query.groupRow context) (expression.eval readers ·)
  | ({ key := .output _, .. }, _) => fun _ => true

/-- Whether the optional condition {lit}`HAVING` reads one value on the rows of a group: the
reader of the condition, and true without a condition. -/
def havingCertain (context : EvalContext) (query : Query) (readers : EvalContext) :
    Option Expr → GroupRows → Bool
  | some condition => readerCertain (query.groupRow context) fun row =>
    truthy (condition.eval readers row)
  | none => fun _ => true

/-- Whether the readers of a group read one value each on its rows, after the calls gave the
values {lit}`values`: the result columns, the {lit}`ORDER BY` terms and {lit}`HAVING`. -/
def groupBlockCertain (context : EvalContext) (query : Query) (values : List Value)
    (rows : GroupRows) : Bool :=
  ((query.columns.zipIdx.all fun column =>
      columnCertain context query (query.readersContext context values) column rows) &&
    query.orderBy.zipIdx.all fun term =>
      termCertain context query (query.readersContext context values) term rows) &&
    havingCertain context query (query.readersContext context values) query.having rows

/-- The values of the calls of a group with the default choices: the value of each call of
{name}`Query.groupCalls` on the rows. -/
def Query.groupCallValues (context : EvalContext) (query : Query) (rows : GroupRows) :
    List Value :=
  query.groupCalls.map fun call => call.eval context rows

/-- Whether a group gives one record, or one removal by {lit}`HAVING`, for each valid choice:
each call of the group gives one value ({name}`callCertain`), and the readers read one value each
after the values of the calls with the default choices ({name}`groupBlockCertain`). -/
def groupRecordCertain (context : EvalContext) (query : Query) (rows : GroupRows) : Bool :=
  (query.groupCalls.all fun call => callCertain context call rows) &&
    groupBlockCertain context query (query.groupCallValues context rows) rows

/-- Whether the records of the kept rows are the same for each valid choice: for an aggregate
query, each group of the evaluator ({name}`queryGroups`) gives one record
({name}`groupRecordCertain`); always true for any other query, which does not choose. -/
def recordsCertainOf (context : EvalContext) (query : Query) :
    Bool → List (List Value) → Bool
  | true => fun rows => (queryGroups context query rows).all (groupRecordCertain context query)
  | false => fun _ => true

/-- {name}`recordsCertainOf` at the flag of the query. -/
def recordsCertain (context : EvalContext) (query : Query) : List (List Value) → Bool :=
  recordsCertainOf context query query.aggregate

/-- Whether the records of a query block are the same for each valid choice on the source rows:
{name}`recordsCertain` on the rows that {lit}`WHERE` keeps ({name}`filtered`). -/
def Query.headCertain (context : EvalContext) (query : Query) (rows : List (List Value)) : Bool :=
  recordsCertain context query (filtered context query rows)

/-!
# Whether a query block is listable

A query block is listable on its source rows ({lit}`Query.listableOn`, ADR 0035, D9) when its
window keeps no row ({lit}`Query.windowEmpty`), or when the records and DISTINCT give
one result for each valid choice. The listing laws, including distinct listings, are in
{lit}`BlockListingLaws.lean`.
-/

/-- Whether the window of a query keeps no row with the values of the context: the bound
{lit}`LIMIT` ({name}`Query.boundLimit`) is 0. This holds for {lit}`LIMIT 0` and for
{lit}`LIMIT ?` with the value 0. SQLite then does not read the {lit}`OFFSET`. -/
def Query.windowEmpty (context : EvalContext) (query : Query) : Bool :=
  query.boundLimit context.parameters == some (some 0)

/-- Whether a query block is listable on the source rows {lit}`rows` (ADR 0035, D9): the window
keeps no row with the values of the context ({name}`Query.windowEmpty`), or the records are the
same for each valid choice ({name}`Query.headCertain`, on the source rows) and
the DISTINCT test of the evaluator ({name}`Query.distinctRecordsCertain`, on the default records)
is true. The tie groups and a window that
keeps rows are not tested. For example, {lit}`SELECT group_concat(v) FROM t LIMIT 0` is listable
on each rows. For a compound query, the test reads only the fields of the block. -/
def Query.listableOn (context : EvalContext) (query : Query) (rows : List (List Value)) : Bool :=
  query.windowEmpty context ||
    (query.headCertain context rows && query.distinctRecordsCertain context rows)

/-- Whether a query block is listable over a database: it is listable on the source rows that
{name}`Query.source` gives ({name}`Query.listableOn`). It is {lean}`false` when
{name}`Query.source` gives {lean}`(none : Option SourceRows)`. {lit}`initial` is the database
that the sources of the initial origin read; use {lean}`(none : Option Database)` outside a
two-state observation. -/
def Query.listable (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database := none) : Bool :=
  match query.source context database initial with
  | some source => query.listableOn context source.rows
  | none => false

/-! Default records and the certainty check for a query block. -/

open Belay.Sqlite.Model.Bags

/-- The records that a block ranks with default group choices and DISTINCT representatives.
Use the block's own records here, including when a compound query contains this block. -/
def Query.defaultBlockRecords (context : EvalContext) (query : Query) (rows : GroupRows) :
    List Record :=
  let found := records context query (filtered context query rows)
  match query.distinct with
  | some cols => distinctRecords cols found
  | none => found

/-- Whether the records and DISTINCT representatives are certain and the window cuts only
groups of equal records. For example, a window that keeps all rows preserves a full tie. -/
def Query.blockCertain (context : EvalContext) (query : Query) (rows : GroupRows) : Bool :=
  query.headCertain context rows && (query.distinctRecordsCertain context rows &&
    Certificates.windowCertain query.offset query.limit (Ranked.rankLists query.recordOrder
      (query.defaultBlockRecords context rows)))

end Belay.Sqlite.Model.Resolved
