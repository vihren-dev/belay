module

public import BelaySqliteDomain.Read.Bounds

@[expose] public section

set_option doc.verso true

/-! Local certainty checks and correlated lookup on a supplied database. -/

namespace Belay.Sqlite.Model.Resolved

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
runs. Its readers also require fixed aggregate records unless LIMIT is zero.
Its first row is certain when the window of one row is ({name}`Query.windowCertain`),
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
      let fixed := bound.limit == some 0 || bound.headCertain context source.rows
      let kept := bound.limit == some 0 || bound.distinctRecordsCertain context source.rows
      { rows := run.rows, fault := if run.overflow then .may else (source.fault.join run.fault).soften,
        firstCertain := fixed &&
          bound.windowCertain context source.rows (some (min 1 (bound.limit.getD 1))) && kept,
        rowsCertain := fixed && bound.windowCertain context source.rows bound.limit &&
          (kept || bound.limit.isNone && bound.offset == 0),
        sourceCertain := fixed && bound.windowCertain context source.rows bound.limit true && kept,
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

/-- A query over a database at a clock value, with the connection counters that it reads and the
values bound to the parameters and the
subqueries of its statement: its source rows ({name}`Query.source`) and its run over them
({name}`Query.run`),
both in the statement's context ({name}`statementContext`); none when a table is
missing. The optional {lit}`initial` database is the one that the sources of the initial origin read
in a
two-state observation; use none otherwise. -/
def Query.runOn (query : Query) (clock : Int) (counters : Counters) (parameters :
    List Value) (database : Database)
    (subqueries : List Query) (initial : Option Database := none) : Option
      (SourceRows × QueryRun) :=
  let context := statementContext clock counters parameters database subqueries initial
  (query.source context database initial).map fun source => (source, query.run context source.rows)

end Belay.Sqlite.Model.Resolved
