module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Steps.AggregateChoicesLaws
import all Belay.Sqlite.Model.Query.Steps.GroupCertain
import all Belay.Sqlite.Model.Query.Steps.GroupInputsLaws
import all Belay.Sqlite.Model.Query.Steps.GroupPartitionLaws
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.QueryResults

public section

set_option doc.verso true

/-! The block relation describes results over a bag of source rows. Each retained record carries
its visible columns and hidden sort keys through DISTINCT, ORDER BY and the window. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- The record of one row of a query that is not an aggregate query: the value of each result
column over the row, an aggregate column over the row as its group, and the sort values. -/
def Query.rowRecord (context : EvalContext) (query : Query) (row : List Value) : Record :=
  let output := query.columns.map fun
    | .scalar expression => expression.eval context row
    | .aggregate aggregate => aggregate.eval context [row]
  (output, query.orderBy.map fun term => match term.key with
    | .expression expression => expression.eval context row
    | .output index => output.getD index .null)

/-- For each context, query that is not an aggregate query, list of rows and certificate: the
records of the rows are the record of each row ({name}`Query.rowRecord`).
Proof sketch: the branch of {name}`records` for a query that is not an aggregate query. -/
theorem records_of_not_aggregate {context : EvalContext} {query : Query}
    (notAggregate : query.aggregate = false) (rows : List (List Value))
    (certificate : BlockCertificate) :
    records context query rows certificate = rows.map (query.rowRecord context) := by
  simp only [records, notAggregate, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Whether a row passes the {lit}`WHERE` condition of a query: each condition is true on it. -/
def wherePasses (context : EvalContext) (query : Query) (row : List Value) : Bool :=
  query.filter.all fun condition => truthy (condition.eval context row)

/-- The possible values of one result column in the context of its group. A scalar
expression reads one row. An aggregate reads the group under {name}`callMeaning`. -/
def columnMeaning (context readers : EvalContext) (rows : Bag (List Value)) :
    Output → ND Value
  | .scalar expression => readerMeaning [] (expression.eval readers ·) rows
  | .aggregate call => callMeaning context call rows

/-- Values of a sort term that reads a group. An expression reads one row. An output
reference has a NULL placeholder until {name}`Query.sortValues` reads the result columns. -/
def termMeaning (readers : EvalContext) (rows : Bag (List Value)) (term : SortTerm) : ND Value :=
  match term.key with
  | .expression expression => readerMeaning [] (expression.eval readers ·) rows
  | .output _ => pure .null

/-- The possible decisions of the HAVING condition. An absent condition keeps the group. -/
def havingMeaning (readers : EvalContext) (rows : Bag (List Value)) : Option Expr → ND Bool
  | some expression => readerMeaning [] (fun row => truthy (expression.eval readers row)) rows
  | none => pure true

/-- The possible records of a group. Each shared aggregate call has one value in the context
of the readers. Each result column, sort expression, and HAVING condition chooses its input
independently. A rejected group gives {lean}`(none : Option Record)`. -/
def Query.groupMeaning (context : EvalContext) (query : Query) (rows : Bag (List Value)) :
    ND (Option Record) := do
  let values ← query.groupCalls.mapM fun call => callMeaning context call rows
  let readers := query.readersContext context values
  query.readersOutcome <$> fun parts =>
    (query.columns.zipIdx.mapM (fun p => columnMeaning context readers rows p.1) parts.1.1 ∧
      query.orderBy.zipIdx.mapM (fun p => termMeaning readers rows p.1) parts.1.2) ∧
      havingMeaning readers rows query.having parts.2

/-- The records before DISTINCT. For an aggregate query each group contributes its record
if HAVING keeps it. For a plain query each source row contributes one record. -/
def Query.recordsMeaning (context : EvalContext) (query : Query) (rows : Bag (List Value)) :
    ND (Bag Record) :=
  if query.aggregate then do
    let groups ← groupsMeaning context query rows
    Bag.filterMap id <$> groups.traverse (query.groupMeaning context)
  else pure (rows.map (query.rowRecord context))

/-- DISTINCT keeps one representative for each class of visible rows. An absent DISTINCT
keeps every record, including its hidden sort keys. -/
def distinctMeaning (distinct : Option (List Collation)) (found : Bag Record) : ND (Bag Record) :=
  match distinct with
  | none => pure found
  | some cols => found.distinct (sameRecord cols)

/-- The permitted rankings of a block with a bound window. WHERE filters source rows.
DISTINCT can choose a record for each visible row class. ORDER BY ranks those records with
their sort keys before the window and the projection of the visible cells. For example,
a hidden sort expression can split records with identical visible cells across different ranks. -/
def Query.blockMeaning (context : EvalContext) (query : Query) (rows : Bag (List Value)) :
    ND (Ranked (List Value)) := do
  let found ← query.recordsMeaning context (rows.filter (wherePasses context query))
  let kept ← distinctMeaning query.distinct found
  let ranked ← Ranked.rank query.recordOrder kept
  Ranked.map Prod.fst <$> ranked.window query.offset query.limit

end Belay.Sqlite.Model.Resolved
