module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Eval.NestedQuery
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

namespace Resolved

/-- Whether SQLite gives the same first values on both sides of a cut before {lit}`position` of
the sorted records, in every order that the {lit}`ORDER BY` terms allow: the cut is at the start
or after the end, or the records around it are not tied, or every record tied with the one
after the cut has the same first value. With {lit}`wholeRows`, compare all result cells instead;
use it for a derived source, whose consumer can read any column. -/
def certainCut (directions : List (Bool × Collation)) (sorted : List Record) (position : Nat)
    (wholeRows : Bool := false) : Bool :=
  match position, sorted[position]? with
  | 0, _ | _, none => true
  | before + 1, some after =>
    match sorted[before]? with
    | none => true
    | some previous =>
      compareSort directions previous.2 after.2 != .eq ||
        (sorted.filter (compareSort directions ·.2 after.2 == .eq)).all
          (fun record => if wholeRows then record.1 == after.1 else record.1.head? == after.1.head?)

/-- Whether the first values of a subquery's window are the same in every order that its
{lit}`ORDER BY` terms allow, for a window of at most {lit}`limit` rows after its
{lit}`OFFSET`: no rows, or both cuts of the window are certain ({name}`certainCut`). Without
{lit}`ORDER BY` every record is tied, as SQLite may read the rows in any order. With
{lit}`wholeRows`, each cut compares complete result rows instead of their first values. -/
def Query.windowCertain (context : EvalContext) (query : Query) (rows : List (List Value)) (limit : Option Nat)
    (wholeRows : Bool := false) :
    Bool :=
  limit == some 0 ||
    let directions := query.orderBy.map fun term => (term.descending, term.collation)
    let sorted := Bags.stableSort (fun a b => (compareSort directions a.2 b.2).isLE)
      (query.uniqueRecords context rows)
    certainCut directions sorted query.offset wholeRows &&
      limit.all (fun count => certainCut directions sorted (query.offset + count) wholeRows)

/-! The subqueries of a statement (ADR 0018, D1): the run of one subquery for an outer row,
and the evaluation context of a statement whose expressions name its subqueries by index.
A subquery's row is the outer row followed by the subquery's own cells, so its sources are
joined after the outer row, and a correlated reference is a cell position. -/

/-- Keep the first enclosing cells up to the given width. Pad a short row with NULL.
For example, use width zero for a top-level source. -/
def outerCells (outer : Nat) (outerRow : List Value) : List Value :=
  outerRow.take outer ++ List.replicate (outer - outerRow.length) .null

/-- The source rows of a subquery for an outer row: its sources joined in written order
({name}`QuerySource.join`) from the outer row, so each row starts with the outer cells; none
when a table is missing. An outer row with fewer cells than {name}`Query.outer`, such as the
row without cells over which the model evaluates a constant term, is filled with NULL, so the
subquery's own cells keep their positions. Excess cells are discarded at {name}`Query.outer`,
so the supplied row cannot shift the query's own cells. With no outer cells this is {name}`Query.source`. -/
def Query.sourceAfter (context : EvalContext) (outer : List Value) (query : Query) (database : Database)
    (initial : Option Database := none) : Option SourceRows :=
  let cells := outerCells query.outer outer
  query.sources.foldlM (QuerySource.join context database initial)
    { rows := [cells], width := cells.length, fault := .none, outer := cells }

/-- The run of a subquery for an outer row: the rows of {name}`Query.settledRun` over its source
rows ({name}`Query.sourceAfter`), with the fault of the sources and of the run softened to
{lean}`Fault.may`, because SQLite evaluates a subquery only when it needs its value. The fault
reads the {lit}`DISTINCT` test of the result rows (the settled run without {lit}`readsOrder`),
which {lit}`EXISTS` reads; the flags of the readers that see the order of the kept records also
read the test of the records ({name}`Query.distinctRecordsCertain`): the first row of a scalar
subquery, the rows of {lit}`IN` when the window has {lit}`LIMIT` or {lit}`OFFSET`, and the rows of
a derived source. With {lit}`LIMIT 0` the window keeps no record, so no reader sees one. A missing
table, an integer overflow and a value of its window that is not an integer
({name}`Query.bindWindow`), which the model does not describe inside a subquery, are
{lean}`Fault.may` too; the window is bound to the values of the context when the subquery
runs. Its first row is certain when the window of one row is ({name}`Query.windowCertain`),
and its first-column multiset when its own window is. Its complete rows are certain when that
window compares every output cell. Its end ({name}`RunEnd`) keeps the failure of the run
without the softening, for a compound that reads it for its terms. -/
def Query.subqueryRun (context : EvalContext) (database : Database) (outer : List Value) (query : Query)
    (initial : Option Database := none) : SubqueryRun :=
  match query.sourceAfter context outer database initial with
  | none => { rows := [], fault := .may, ending := .may }
  | some source => match query.bindWindow context.parameters with
    | none => { rows := [], fault := .may, ending := .mismatch }
    | some bound =>
      let run := bound.settledRun context source.rows (readsOrder := false)
      let kept := bound.limit == some 0 || bound.distinctRecordsCertain context source.rows
      { rows := run.rows, fault := if run.overflow then .may else (source.fault.join run.fault).soften,
        firstCertain :=
          bound.windowCertain context source.rows (some (min 1 (bound.limit.getD 1))) && kept,
        rowsCertain := bound.windowCertain context source.rows bound.limit &&
          (kept || bound.limit.isNone && bound.offset == 0),
        sourceCertain := bound.windowCertain context source.rows bound.limit true && kept,
        ending := if run.mismatch then .mismatch else if run.overflow then .overflow !bound.groupBy.isEmpty
          else match source.fault.join run.fault with
            | .none => .done
            | .may => .may
            | .must => .function }

/-- The context of a statement's subqueries at a nesting depth, with the statement's clock value,
the counters of its connection and the values bound to its parameters at every depth: with no depth left, the plain context
with the values; else subquery {lit}`index` runs ({name}`Query.subqueryRun`) in the context one
depth below, which serves the subqueries that its own expressions name, all later in the list. Every depth
reads the sources of the initial origin from the same optional {lit}`initial` database of a two-state
observation; use none outside one. -/
def subqueryContext (clock : Int) (counters : Counters) (parameters : List Value) (database : Database) (subqueries : List Query)
    (initial : Option Database := none) : Nat → EvalContext
  | 0 => { EvalContext.plain clock with parameters, counters }
  | depth + 1 =>
    { clock, parameters, counters, subqueries := fun index outer => match subqueries[index]? with
        | some query => query.subqueryRun (subqueryContext clock counters parameters database subqueries initial depth) database outer
            initial
        | none => { rows := [], fault := .none } }

/-- The evaluation context of a statement at a clock value, with the counters of its connection
and the values bound to its parameters, over a database and the optional initial database of a two-state observation:
its subqueries at the depth of their number
({name}`subqueryContext`), which bounds their nesting because each subquery's expressions name
only later ones. Without subqueries it is the plain context with the counters and the values. Use {lean}`([] : List Value)` for
the values of a statement that binds none, such as a trigger body. -/
def statementContext (clock : Int) (counters : Counters) (parameters : List Value) (database : Database) (subqueries : List Query)
    (initial : Option Database := none) : EvalContext :=
  subqueryContext clock counters parameters database subqueries initial subqueries.length

end Resolved

/-- A query over a database at a clock value, with the connection counters that it reads and the
values bound to the parameters and the
subqueries of its statement: its source rows ({name}`Resolved.Query.source`) and its run over them
({name}`Resolved.Query.run`),
both in the statement's context ({name}`Resolved.statementContext`); none when a table is
missing. The optional {lit}`initial` database is the one that the sources of the initial origin read
in a
two-state observation; use none otherwise. -/
def Resolved.Query.runOn (query : Resolved.Query) (clock : Int) (counters : Counters) (parameters :
    List Value) (database : Database)
    (subqueries : List Resolved.Query) (initial : Option Database := none) : Option
      (Resolved.SourceRows × Resolved.QueryRun) :=
  let context := Resolved.statementContext clock counters parameters database subqueries initial
  (query.source context database initial).map fun source => (source, query.run context source.rows)

namespace Resolved

/-- The order of a query's records by its {lit}`ORDER BY` terms: {lit}`query.recordOrder a b` is
true when the sort values of {lit}`a` come before those of {lit}`b`, or tie with them, by the
direction and the collation of each term ({name}`compareSort`). Without {lit}`ORDER BY`, it is
true for every two records. -/
def Query.recordOrder (query : Query) (first second : Record) : Bool :=
  (compareSort (query.orderBy.map fun term => (term.descending, term.collation)) first.2 second.2).isLE

/-- The tie groups of a query's result rows: the records ({name}`Query.uniqueRecords`) in the
stable order of {name}`Query.recordOrder`, cut into the longest runs that the {lit}`ORDER BY`
terms do not separate ({name}`Bags.Ranked.rankLists`), each run as the list of its result rows.
Without {lit}`ORDER BY`, all the rows are one group. -/
def Query.tieGroupRows (context : EvalContext) (query : Query) (rows : List (List Value)) :
    List (List (List Value)) :=
  (Bags.Ranked.rankLists query.recordOrder (query.uniqueRecords context rows)).map (·.map Prod.fst)

/-- Every result that SQLite may give for the query over its source rows, as ranked rows
({name}`Bags.Ranked`) in canonical form ({name}`Bags.Ranked.canon`): the tie groups of the query
({name}`Query.tieGroupRows`), and each choice of the rows that the window of {lit}`OFFSET` and
{lit}`LIMIT` takes from a group that it cuts ({name}`Bags.Ranked.windowResults`). Each list of
rows that a result permits ({name}`Bags.Ranked.arrange`) is a list that SQLite may give. For
example, {lit}`SELECT a FROM t ORDER BY a LIMIT 1` over the values 1, 1 and 2 has one result, the
group of one row 1, and {lit}`SELECT a FROM t ORDER BY b LIMIT 1` over the rows {lit}`(1, 0)` and
{lit}`(2, 0)` has two, one for each row. -/
def Query.possibleResults (context : EvalContext) (query : Query) (rows : List (List Value)) :
    List (Bags.Ranked (List Value)) :=
  (Bags.Ranked.windowResults query.offset query.limit (query.tieGroupRows context rows)).map Bags.Ranked.canon

/-! Streaming, failure and ordering tests for SELECT as an insertion source. -/

/-- Whether the query reads one table by a scan, row by row, without a step that holds rows back: one
table as the only source, no compound, no aggregate, no {lit}`DISTINCT`, no {lit}`ORDER BY`, and no
{lit}`OFFSET` (after the binding of a parameter of the window, {name}`Query.bindWindow`). SQLite then evaluates the {lit}`WHERE` condition and the result columns of each row
when it reads the row, so the first row that fails stops the production. -/
def Query.scansRows (query : Query) : Bool :=
  query.compound.isNone && !query.aggregate && query.groupBy.isEmpty && query.distinct.isNone &&
    query.orderBy.isEmpty && query.offset == 0 &&
    (match query.sources with
      | [join] => (match join.source with
        | .table _ => true
        | .initialTable _ | .each .. | .subquery .. | .pragma _ => false)
      | [] | _ :: _ :: _ => false)

/-- The fault of reading one source row of a query that {name}`Query.scansRows`: the fault of the
{lit}`WHERE` condition, else, for a row that it keeps, the fault of the result columns. -/
def Query.rowFault (context : EvalContext) (query : Query) (row : List Value) : Fault :=
  let columns := (query.columns.flatMap Output.scalars).foldl (fun fault term => fault.join (term.evaluate context row).2) Fault.none
  match query.filter with
  | none => columns
  | some condition =>
    let (value, fault) := condition.evaluate context row
    if fault != .none then fault else if truthy value then columns else .none

/-- Whether the query gives its rows in an order that the model describes without a choice of
SQLite: a total {lit}`ORDER BY`, where the rows of each group of equal sort keys are the same row. -/
def Query.totallyOrdered (context : EvalContext) (query : Query) (rows : List (List Value)) : Bool :=
  !query.orderBy.isEmpty && (query.tieGroupRows context rows).all fun group => group.eraseDups.length ≤ 1

/-- Whether a {lit}`WHERE` condition has an {lit}`OR`, which SQLite may answer with several indexes
one after the other. -/
def Query.hasOrCondition (query : Query) : Bool :=
  query.filter.any (·.any fun term => term matches .or ..)

end Resolved

end Belay.Sqlite.Model
