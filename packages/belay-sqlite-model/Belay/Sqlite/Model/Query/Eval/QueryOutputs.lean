module

public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
import Belay.Sqlite.Model.Bags.Exec -- shake: keep
import Belay.Sqlite.Model.Certificates.Exec
import Belay.Sqlite.Model.Query.Eval.QueryOperations

public section

set_option doc.verso true

/-! The result rows of a query over its source rows (ADR 0012, slice 1; ADR 0018, D3): the
records of its rows or groups, with the values of its aggregates for the expressions of each
group and {lit}`HAVING`; the rows of {lit}`SELECT DISTINCT`; then a stable sort by the
{lit}`ORDER BY` terms and the window. -/

namespace Belay.Sqlite.Model.Resolved

/-- The context of one group of an aggregate query: the values of the query's aggregates over
the group's rows ({name}`EvalContext.aggregates`), which its expressions name, each with its
choice ({name}`GroupCertificate.call`). -/
def Query.groupContext (context : EvalContext) (query : Query) (group : List (List Value))
    (choice : GroupCertificate := {}) : EvalContext :=
  { context with
    aggregates := query.aggregates.map fun call => call.eval context group (choice.call call) }

/-- The record of one group of an aggregate query: its result row and its sort values. A scalar
result column reads the row of the group ({name}`Query.groupRow`), or the group's first row when
the column is in {lit}`Query.firstRowColumns`, in the context of the group's aggregate values
({name}`Query.groupContext`); an aggregate column is the aggregate over the group. A sort key of an
expression reads the row of the group, and a sort key that names a result column reads that column
of the result row. A reader with an entry in the choice reads the row of the entry instead
({name}`GroupCertificate.columnRow`, {name}`GroupCertificate.orderRow`), and an aggregate column
reads in the arrangement of its entry ({name}`GroupCertificate.columnCall`). -/
def Query.groupRecord (context : EvalContext) (query : Query) (group : List (List Value))
    (choice : GroupCertificate := {}) : Record :=
  let output := query.columns.zipIdx.map fun
    | (.scalar expression, index) => expression.eval (query.groupContext context group choice)
      (choice.columnRow index (if query.firstRowColumns.contains index then group.headD []
        else query.groupRow context group))
    | (.aggregate aggregate, index) => aggregate.eval context group (choice.columnCall index)
  (output, query.orderBy.zipIdx.map fun (term, index) => match term.key with
    | .expression expression => expression.eval (query.groupContext context group choice)
      (choice.orderRow index (query.groupRow context group))
    | .output position => output.getD position .null)

/-- Whether {lit}`HAVING` keeps a group of an aggregate query: each of its conditions is true
({name}`truthy`) over the row of the group ({name}`Query.groupRow`), or the row of the choice
({name}`GroupCertificate.havingRowOr`), in the context of the group's aggregate values
({name}`Query.groupContext`). A condition that is NULL or false does not keep the group. A query
without {lit}`HAVING` keeps every group. -/
def Query.keepsGroup (context : EvalContext) (query : Query) (group : List (List Value))
    (choice : GroupCertificate := {}) : Bool :=
  query.having.all fun condition => truthy (condition.eval (query.groupContext context group choice)
    (choice.havingRowOr (query.groupRow context group)))

/-- The result rows and sort values of a query, one per source row, or one per group of an
aggregate query for which {lit}`HAVING` is true ({name}`Query.keepsGroup`), made by
{name}`Query.groupRecord` with the choices of the group in the certificate
({name}`BlockCertificate.group`). -/
def records (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate := {}) : List Record :=
  if query.aggregate then
    (queryGroups context query rows).filterMap fun group =>
      if query.keepsGroup context group (certificate.group group) then
        some (query.groupRecord context group (certificate.group group))
      else none
  else
    rows.map fun row =>
      let output := query.columns.map fun
        | .scalar expression => expression.eval context row
        | .aggregate aggregate => aggregate.eval context [row]
      (output, query.orderBy.map fun term => match term.key with
        | .expression expression => expression.eval context row
        | .output index => output.getD index .null)

/-- The records of {lit}`SELECT DISTINCT`: the first record of each set of records whose rows
compare equal ({name}`sameOutput`), in order. -/
def distinctRecords (collations : List Collation) (found : List Record) : List Record :=
  found.foldl (fun kept record => if kept.any (sameOutput collations ·.1 record.1) then kept else kept ++ [record]) []

/-- A compound output row with fresh sort keys. Output keys read that row. Expression keys,
which resolution does not give a compound, read the outer row. -/
def Query.compoundRecord (context : EvalContext) (query : Query) (outer row : List Value) :
    Record :=
  (row, query.orderBy.map fun term => match term.key with
    | .output index => row.getD index .null
    | .expression expression => expression.eval context outer)

/-- The records of a compound query for an outer row. Each combined row receives fresh keys
from {name}`Query.compoundRecord`. Use the default choices for input order. -/
def Query.compoundRecords (context : EvalContext) (query : Query) (compound : Compound)
    (outer : List Value)
    (choices : CompoundChoices (compoundOperators compound.rest) :=
      CompoundChoices.sample (compoundOperators compound.rest)) :
    List Record :=
  (compound.combined context outer choices).1.map (query.compoundRecord context outer)

/-- The records of a query that its sort and window read: {name}`records` of the rows that
{lit}`WHERE` keeps, with only the first of equal rows for {lit}`SELECT DISTINCT`, in the arrangement
of the certificate ({lit}`BlockCertificate.distinct`). The records of a compound query are those
of its terms for its one source row, the outer row ({name}`Query.compoundRecords`). -/
def Query.uniqueRecords (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate := {}) : List Record :=
  match query.compound with
  | some compound => query.compoundRecords context compound (rows.headD [])
  | none =>
    let found := records context query (filtered context query rows) certificate
    match query.distinct with
    | some collations => distinctRecords collations (certificate.distinct.getD found)
    | none => found

/-- Whether two records are in one class of {lit}`SELECT DISTINCT` under the collations
{lit}`collations`: their result rows compare equal ({name}`sameOutput`). The sort values are not
compared. -/
def sameRecord (collations : List Collation) (first second : Record) : Bool :=
  sameOutput collations first.1 second.1

/-- Whether {lit}`SELECT DISTINCT` keeps the same records in every order in which SQLite may read
them: the certainty test ({name}`Certificates.classesSingle` under
{name}`sameRecord`) on the records of the rows that {lit}`WHERE` keeps. Two records of one class
must be the same values, with their sort values, because the kept record brings its sort values
to ORDER BY. Always {lean}`true` for a query without {lit}`DISTINCT`. -/
def Query.distinctRecordsCertain (context : EvalContext) (query : Query)
    (rows : List (List Value)) : Bool :=
  match query.distinct with
  | none => true
  | some collations =>
    Certificates.classesSingle (sameRecord collations)
      (records context query (filtered context query rows))

/-- Whether {lit}`SELECT DISTINCT` keeps the same result rows in every order in which SQLite may
read them: the certainty test ({name}`Certificates.classesSingle` under
{name}`sameOutput`) on the result rows of the records of the rows that {lit}`WHERE` keeps. Two rows
of one class must be the same values; their sort values are not compared. So the kept rows are
certain as a bag, but their order and their sort values can depend on the plan. Only a reader that
reads neither reads this test (see {lit}`Query.distinctSettled`). Always {lean}`true` for a query
without {lit}`DISTINCT`. -/
def Query.distinctRowsCertain (context : EvalContext) (query : Query)
    (rows : List (List Value)) : Bool :=
  match query.distinct with
  | none => true
  | some collations =>
    Certificates.classesSingle (sameOutput collations)
      ((records context query (filtered context query rows)).map Prod.fst)

/-- The result rows of a query over its source rows ({lit}`Query.source`): the records
({name}`Query.uniqueRecords`), a stable sort by the {lit}`ORDER BY` terms, the tie groups
arranged by the certificate ({name}`arrangeTies`), then the window. {lit}`Query.run` gives them
with the fault of the query. Without a choice, use the default {lean}`({} : BlockCertificate)`,
which gives the stable order. -/
def Query.results (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate := {}) : List (List Value) :=
  let directions := query.orderBy.map fun term => (term.descending, term.collation)
  let sorted := arrangeTies (Bags.Ranked.ties fun a b => (compareSort directions a.2 b.2).isLE)
    certificate.ties
    (Bags.stableSort (fun a b => (compareSort directions a.2 b.2).isLE)
      (query.uniqueRecords context rows certificate))
  let window := sorted.drop query.offset
  (match query.limit with | some limit => window.take limit | none => window).map Prod.fst

/-! A query over its source rows: its result rows, whether SQLite stops it with
{lit}`integer overflow`, and whether a JSON function of it fails (ADR 0013, D2). SQLite
does not evaluate a row that {lit}`WHERE`, {lit}`LIMIT` or {lit}`OFFSET` leaves out, and
evaluates a constant {lit}`WHERE` term once before it reads the rows; the fault of a query
follows these rules from the faults of its expressions ({lit}`Expr.evaluate`). -/

/-- Whether some JSON call of one of the expressions may fail over one of the rows. -/
def anyMayFail (context : EvalContext) (rows : List (List Value)) (expressions : List Expr) : Bool :=
  rows.any fun row => expressions.any (·.mayFailOn context row)

/-- The operands that select a group's representative row. A block without a deciding
aggregate has no such operands. -/
def Query.decidingOperands (q : Query) : List Expr :=
  q.deciding.toList.flatMap fun a => (Output.aggregate a).operands

/-- Whether a deciding operand names a subquery that can select the group's representative. -/
def Query.decidingReads (q : Query) : Bool :=
  q.decidingOperands.any (·.any Expr.namesSubquery)

/-- Whether the query joins sources: it has more than one, or a {lit}`json_each` source. -/
def Query.joined (query : Query) : Bool :=
  query.sources.length > 1 || query.sources.any (·.source.isEach)

/-- Whether some fallible call of the query ({name}`Expr.isFallibleCall`: a JSON call or a
function that can fail) may fail over its source rows. The row with no cells, {lit}`[]`,
reads NULL in every column. A query that joins sources ({name}`Query.joined`) and has a
fallible call may fail, because SQLite may evaluate a condition over a part of
a joined row. The failures of {lit}`json_each` itself are not JSON calls of an
expression; {lit}`Query.source` gives their fault. Otherwise, and also for a joined query,
whose subqueries can give a value that the model does not describe:
* {lit}`WHERE` over every source row and over {lit}`[]`, because SQLite evaluates a
  constant term once before it reads the rows (checked: {lit}`DELETE FROM t WHERE
  json_extract('x', '$')` fails over an empty table);
* the result columns, aggregate operands, and {lit}`GROUP BY` and {lit}`ORDER BY` keys
  over every row that passes {lit}`WHERE`, and in an aggregate query also over {lit}`[]`,
  because SQLite evaluates the result row of an empty group over NULL cells. -/
def Query.mayFail (context : EvalContext) (query : Query) (rows : List (List Value)) : Bool :=
  (query.joined && query.expressions.any (·.any Expr.isFallibleCall)) ||
    let kept := filtered context query rows ++ if query.aggregate then [[]] else []
    anyMayFail context ([] :: rows) query.filter.toList ||
    anyMayFail context kept query.keptExpressions

/-- Whether SQLite certainly reports a JSON failure of the query over its source rows,
which the model describes only for a query without {lit}`FROM` (no source) and without {lit}`LIMIT 0` (checked natively): its {lit}`WHERE`
fails on the one row; or the row passes {lit}`WHERE` and an aggregate operand fails, also
with {lit}`OFFSET`; or the row passes, no {lit}`OFFSET` skips it, and a scalar result column
fails. -/
def Query.mustFail (context : EvalContext) (query : Query) (rows : List (List Value)) : Bool :=
  query.sources.isEmpty && query.limit != some 0 && rows.any fun row =>
    query.filter.any (·.mustFailOn context row) ||
    (query.filter.all (fun condition => truthy (condition.eval context row)) &&
      ((query.columns.flatMap Output.operands).any (·.mustFailOn context row) ||
        (query.offset == 0 && (query.columns.flatMap Output.scalars).any (·.mustFailOn context row))))

/-- Whether a query fails over its source rows, so that SQLite stops the statement with the
{lit}`integer overflow` error: an aggregate query without {lit}`LIMIT 0` in which an
aggregate of a result column, or one that its expressions name, fails ({name}`Aggregate.fails`)
for some group, in the arrangement that the certificate gives the call
({name}`GroupCertificate.call`, {name}`GroupCertificate.columnCall`). With
{lit}`LIMIT 0`, SQLite skips the evaluation and returns no rows. -/
def Query.fails (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate := {}) : Bool :=
  query.aggregate && query.limit != some 0 &&
    (queryGroups context query (filtered context query rows)).any fun group =>
      query.aggregates.any
          (fun call => call.fails context group ((certificate.group group).call call)) ||
        query.columns.zipIdx.any fun
          | (.aggregate aggregate, index) =>
            aggregate.fails context group ((certificate.group group).columnCall index)
          | (.scalar _, _) => false

/-- A query run over its source rows: the result rows, the fault of its JSON calls, whether an
aggregate overflows, and whether a value of its window is not an integer. -/
structure QueryRun where
  /-- The result rows ({name}`Query.results`). -/
  rows : List (List Value)
  /-- The fault of the run. For a compound query, it is the fault of {lit}`Query.compoundRun`.
  For a query that is not compound, it is {lean}`Fault.none` when the window does not bind
  ({name}`Query.bindWindow`). For a query that is not compound and whose window binds, the tests
  read the bound query, in this order:
  - {lean}`Fault.must` when the query certainly fails ({name}`Query.mustFail`).
  - Else {lean}`Fault.may` when it possibly fails ({name}`Query.mayFail`).
  - Else {lean}`Fault.none`.

  A {lit}`SELECT DISTINCT` whose kept records SQLite's plan chooses does not fail, so it
  gives no fault here; the meaning of the block permits each kept record. -/
  fault : Fault
  /-- Whether SQLite stops the query with {lit}`integer overflow` ({name}`Query.fails`). -/
  overflow : Bool
  /-- Whether SQLite stops the query with {lit}`datatype mismatch` before it reads a row, because
  a value bound to {lit}`LIMIT ?` or {lit}`OFFSET ?` is not an integer ({name}`Query.bindWindow`). -/
  mismatch : Bool

/-- The run of a compound query for an outer row: the rows of the bound query
({name}`Query.results`), none for a window value that is not an integer, and the end of the
compound ({name}`Compound.ending`) as the fault, the overflow and the mismatch of the run. A run
that ends without a failure has the fault {lean}`Fault.may` when an operator keeps rows that
SQLite's plan chooses ({name}`Compound.combined`). -/
def Query.compoundRun (context : EvalContext) (query : Query) (compound : Compound)
    (rows : List (List Value)) (certificate : BlockCertificate := {}) : QueryRun :=
  let outer := rows.headD []
  let ending := compound.ending context query outer
  { rows :=
      ((query.bindWindow context.parameters).map (·.results context rows certificate)).getD [],
    fault := match ending with
      | .done => if (compound.combined context outer).2 then .none else .may
      | .may => .may
      | .function => .must
      | .overflow _ | .mismatch => .none,
    overflow := match ending with
      | .overflow _ => true
      | .done | .may | .function | .mismatch => false,
    mismatch := ending == .mismatch }

/-- Run the query over its source rows ({lit}`Query.source`) with its window bound to the values
of the context ({name}`Query.bindWindow`): the result rows, the fault and the overflow of the
bound query. When a bound value is
not an integer, the run has no rows, no fault and no overflow, and it is a mismatch. A compound
query runs as {name}`Query.compoundRun`. The certificate gives the choices of the rows and of the
overflow; the faults do not read it. Without a choice, use {lean}`({} : BlockCertificate)`. -/
def Query.run (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate := {}) : QueryRun :=
  match query.compound with
  | some compound => query.compoundRun context compound rows certificate
  | none => match query.bindWindow context.parameters with
    | none => { rows := [], fault := .none, overflow := false, mismatch := true }
    | some bound =>
      { rows := bound.results context rows certificate,
        fault := if bound.mustFail context rows then .must
          else if bound.mayFail context rows then .may else .none,
        overflow := bound.fails context rows certificate, mismatch := false }

/-- The order of a query's records by its {lit}`ORDER BY` terms: {lit}`query.recordOrder a b` is
true when the sort values of {lit}`a` come before those of {lit}`b`, or tie with them, by the
direction and the collation of each term ({name}`compareSort`). Without {lit}`ORDER BY`, it is
true for every two records. -/
def Query.recordOrder (query : Query) (first second : Record) : Bool :=
  (compareSort (query.orderBy.map fun term => (term.descending, term.collation)) first.2 second.2).isLE

end Belay.Sqlite.Model.Resolved
