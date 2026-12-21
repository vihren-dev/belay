module

import Belay.Sqlite.Model.Query.Eval.BlockCertificate
import Belay.Sqlite.Model.Query.Eval.GroupRow
import Belay.Sqlite.Model.Query.Eval.QueryEval
import Belay.Sqlite.Model.Query.Steps.CallCertain
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-!
# The certainty decisions of a group and of the records of a query

Each test examines the rows that WHERE keeps. When every aggregate call and reader is certain,
each valid certificate gives the same records.
-/

namespace Belay.Sqlite.Model.Resolved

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

end Belay.Sqlite.Model.Resolved
