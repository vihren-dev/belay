module

import Belay.Sqlite.Model.Bags.Exec -- shake: keep
import Belay.Sqlite.Model.Certificates.Certainty
import Belay.Sqlite.Model.Query.Eval.CompoundRows
import Belay.Sqlite.Model.Query.Eval.GroupRow
import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices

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

end Belay.Sqlite.Model.Resolved
