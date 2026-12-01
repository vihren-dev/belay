import Belay.Sqlite.Model.Queries.Steps.CallStepTests
import Belay.Sqlite.Model.Queries.Steps.RowReader
import Belay.Sqlite.Model.Queries.Steps.AllStepLists
import Belay.Sqlite.Model.Queries.Steps.KeyedEntries
import Belay.Sqlite.Model.Certificates.Once
import Belay.Sqlite.Model.Certificates.Transport
import Belay.Sqlite.Model.Certificates.Through

set_option doc.verso true

/-!
# The steps of one group of an aggregate query

The step of a group (ADR 0035, D2, P4, P5, P6) reads the list of the rows of the group. It first
gives a value to each aggregate call that the expressions name, once for equal calls
({lit}`groupCallsStep`). Then each reader reads a row that it chooses independently
({lit}`groupBlock`): the result columns ({lit}`columnStep`), the {lit}`ORDER BY` terms with an
expression ({lit}`termStep`) and the {lit}`HAVING` condition ({lit}`havingStep`), in the context
of the values of the calls. {lit}`composedGroupStep` joins the two parts with
{lit}`Step.once`. Its result is the record of the group, or
{lean}`(none : Option Belay.Sqlite.Model.Resolved.Record)` when {lit}`HAVING` removes the group.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The rows of one group, in the order of the evaluator. -/
abbrev GroupRows := List (List Value)

/-- The choice of a result column: the choice of an aggregate column, and the row of a scalar
column. Each column reads only its part. -/
abbrev ColumnChoice := CallChoice × Option (List Value)

/-- The choice of the readers of a group: the choices of the result columns, of the
{lit}`ORDER BY` terms and of {lit}`HAVING`. -/
abbrev ReadersChoice := (List ColumnChoice × List (Option (List Value))) × Option (List Value)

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

/-- The step of the scalar result column {lit}`expression` at position {lit}`index`: a reader of
one row in the context {lit}`readers`, which reads the row part of its choice. -/
def scalarColumnStep (context : EvalContext) (query : Query) (readers : EvalContext)
    (expression : Expr) (index : Nat) :
    Step GroupRows ColumnChoice Value (Bag (List Value)) Value :=
  (readerStep (query.columnFallback context index) [] (expression.eval readers ·)).transport
    (fun _ choice => choice.2) (fun _ row => ({}, row))

/-- The step of the aggregate result column {lit}`call`: the step of the call, which reads the
call part of its choice. -/
def aggregateColumnStep (context : EvalContext) (call : Aggregate) :
    Step GroupRows ColumnChoice Value (Bag (List Value)) Value :=
  (callStep context call).transport (fun _ choice => choice.1) (fun _ choice => (choice, none))

/-- The step of the result column {lit}`column` at position {lit}`index`: {name}`scalarColumnStep`
or {name}`aggregateColumnStep`. -/
def columnStep (context : EvalContext) (query : Query) (readers : EvalContext) :
    Output × Nat → Step GroupRows ColumnChoice Value (Bag (List Value)) Value
  | (.scalar expression, index) => scalarColumnStep context query readers expression index
  | (.aggregate call, _) => aggregateColumnStep context call

/-- The step of the {lit}`ORDER BY` term {lit}`term` at a position: a reader of one row in the
context {lit}`readers` for an expression key, and {lean}`Value.null` without a choice for a key
that names a result column, which {lit}`Query.sortValues` replaces by the value of the column. -/
def termStep (context : EvalContext) (query : Query) (readers : EvalContext) :
    SortTerm × Nat → Step GroupRows (Option (List Value)) Value (Bag (List Value)) Value
  | ({ key := .expression expression, .. }, _) =>
    readerStep (query.groupRow context) [] (expression.eval readers ·)
  | ({ key := .output _, .. }, _) => fixedStep .null

/-- The step of the condition {lit}`having`: a reader of one row in the context {lit}`readers`
that gives whether the condition is true ({name}`truthy`), or {lean}`true` without a choice for a
query without {lit}`HAVING`. -/
def havingStep (context : EvalContext) (query : Query) (readers : EvalContext) :
    Option Expr → Step GroupRows (Option (List Value)) Bool (Bag (List Value)) Bool
  | some condition =>
    readerStep (query.groupRow context) [] fun row => truthy (condition.eval readers row)
  | none => fixedStep true

/-- The sort values of a group: the value of each {lit}`ORDER BY` term in {lit}`values`, or for a
term that names a result column the value of that column in {lit}`output`. -/
def Query.sortValues (query : Query) (output values : List Value) : List Value :=
  List.zipWith (fun (term : SortTerm × Nat) value => match term.1.key with
    | .expression _ => value
    | .output position => output.getD position .null) query.orderBy.zipIdx values

/-- The result of the readers of a group: the record of the result row {lit}`output` with its
sort values, when {lit}`keep` is true, else {lean}`(none : Option Record)`. -/
def Query.readersOutcome (query : Query) (parts : (List Value × List Value) × Bool) :
    Option Record :=
  if parts.2 then some (parts.1.1, query.sortValues parts.1.1 parts.1.2) else none

/-- The readers of a group in the context {lit}`readers`, each with its own choice: the result
columns, the {lit}`ORDER BY` terms and {lit}`HAVING`. -/
def readersParts (context : EvalContext) (query : Query) (readers : EvalContext) :
    Step GroupRows ReadersChoice ((List Value × List Value) × Bool) (Bag (List Value))
      ((List Value × List Value) × Bool) :=
  ((Step.all Bag.ofList (query.columns.zipIdx.map (columnStep context query readers))).pair
      (Step.all Bag.ofList (query.orderBy.zipIdx.map (termStep context query readers)))).pair
    (havingStep context query readers query.having)

/-- The readers of a group after its calls gave the values {lit}`values`: the parts of
{name}`readersParts`, with the result of {name}`Query.readersOutcome`. -/
def groupBlock (context : EvalContext) (query : Query) (values : List Value) :
    Step GroupRows ReadersChoice (Option Record) (Bag (List Value)) (Option Record) :=
  (readersParts context query (query.readersContext context values)).mapOut
    (fun run => query.readersOutcome
      ((readersParts context query (query.readersContext context values)).shown run))
    id query.readersOutcome

/-- The step of the calls of a group: the step of each call of {name}`Query.groupCalls`, each
with its own choice. -/
def groupCallsStep (context : EvalContext) (query : Query) :
    Step GroupRows (List CallChoice) (List Value) (Bag (List Value)) (List Value) :=
  Step.all Bag.ofList (query.groupCalls.map (callStep context))

/-- The step of one group, composed from its parts: the calls choose once, and the readers read
the values of the calls ({name}`Step.once`). -/
def composedGroupStep (context : EvalContext) (query : Query) :
    Step GroupRows (List CallChoice × ReadersChoice) (Option Record) (Bag (List Value))
      (Option Record) :=
  Step.once (groupCallsStep context query) id
    (fun values => (groupBlock context query values).meaning)
    fun run => groupBlock context query ((groupCallsStep context query).shown run)

end Belay.Sqlite.Model.Resolved
