module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Calm.PragmaRun
import Belay.Sqlite.Model.Query.Eval.QueryEvaluation

public section

set_option doc.verso true

/-! The joins of a query (ADR 0012, amendments 2 and 3; ADR 0013, D5): the rows so far
joined with the rows of one more source. A joined row is the concatenation of the cells
of its sources. An inner join keeps the matching rows of the product; a left join adds
each unmatched left row with NULL in the columns of the source; a right join adds each row
of the source that no left row matches with NULL in the columns of the left input; a full
join adds both. -/

namespace Belay.Sqlite.Model

namespace Resolved

/-- Whether the {lit}`ON` condition of the join is true for the joined row; a join
without a condition matches every row. -/
def QuerySource.matches (context : EvalContext) (join : QuerySource) (joined : List Value) : Bool :=
  join.condition.all fun condition => truthy (condition.eval context joined)

/-- The rows of a join for one left row: the concatenation with each row of the joined
source, in its order, for which the {lit}`ON` condition is true (R-44414-54710,
R-38465-03616). -/
def joinMatches (context : EvalContext) (row : List Value) (join : QuerySource) (candidates : List (List Value)) : List (List Value) :=
  candidates.filterMap fun cells =>
    let joined := row ++ cells
    if join.matches context joined then some joined else none

/-- The rows that one left row gives in a join with a source of {lit}`width` columns: its
{name}`joinMatches`; for a left or full join without a match, one row with NULL in every
column of the source (R-24610-05866). -/
def joinRow (context : EvalContext) (join : QuerySource) (width : Nat) (candidates : List (List Value)) (row : List Value) :
    List (List Value) :=
  match join.kind with
  | .inner | .right => joinMatches context row join candidates
  | .left | .full =>
    if (joinMatches context row join candidates).isEmpty then [row ++ List.replicate width .null]
    else joinMatches context row join candidates

/-- The rows of the joined source that no left row matches. -/
def unmatchedRight (context : EvalContext) (left : List (List Value)) (join : QuerySource) (candidates : List (List Value)) :
    List (List Value) :=
  candidates.filter fun cells => !left.any fun row => join.matches context (row ++ cells)

/-- The rows of a join of a table, whose rows are {lit}`candidates` with {lit}`width` cells,
after the rows so far, which have {lit}`leftWidth` cells: the rows of {name}`joinRow` for
each left row, in order; for a right or full join, then each row of {name}`unmatchedRight`
with NULL in the cells of the left input after the enclosing query's {lit}`outer` cells
(R-15753-04279, R-18902-30764). Use {lean}`([] : List Value)` outside a subquery. -/
def joinRows (context : EvalContext) (leftWidth : Nat) (left : List (List Value)) (join : QuerySource) (width : Nat)
    (candidates : List (List Value)) (outer : List Value := []) : List (List Value) :=
  left.flatMap (joinRow context join width candidates) ++ match join.kind with
    | .right | .full => (unmatchedRight context left join candidates).map
        ((outer ++ List.replicate (leftWidth - outer.length) .null) ++ ·)
    | .inner | .left => []

/-- The number of columns of {lit}`json_each`: {lit}`key`, {lit}`value`, {lit}`type`,
{lit}`atom`, {lit}`id`, {lit}`parent`, {lit}`fullkey`, {lit}`path`, and the hidden {lit}`json`
and {lit}`root`. -/
def eachWidth : Nat := 10

/-- The rows of the sources so far: the joined rows, the number of cells of each, and the
fault of the {lit}`json_each` calls among them. -/
structure SourceRows where
  /-- The joined rows. -/
  rows : List (List Value)
  /-- The number of cells of a joined row. -/
  width : Nat
  /-- {lean}`Fault.may` when a {lit}`json_each` call over a row so far fails, else
  {lean}`Fault.none`. -/
  fault : Fault
  /-- The enclosing query's cells, kept even when an earlier source gives no rows.
  A derived source reads these cells; an unmatched right row retains them. -/
  outer : List Value := []

/-- The rows so far joined with the rows of one table in rowid order ({name}`joinRows`): the
rows and the width of the table come from the table itself, whichever database it is from. -/
def QuerySource.joinTable (context : EvalContext) (state : SourceRows) (join : QuerySource) (table : Table) : SourceRows :=
  { state with
    rows := joinRows context state.width state.rows join table.shape.columns.length (sourceRows table) state.outer,
    width := state.width + table.shape.columns.length }

end Resolved

/-! The window of a query whose {lit}`LIMIT` or {lit}`OFFSET` is a parameter (ADR 0019, slice 1):
when the query starts, SQLite reads the bound values with {lit}`OP_MustBeInt`, which fails the
statement with {lit}`datatype mismatch` for a value that is not an integer. -/

/-- The integer that SQLite's {lit}`OP_MustBeInt` reads from a {lit}`LIMIT` or {lit}`OFFSET`
value: the integer of the NUMERIC store of the value ({name}`numericStore`) when it is a 64-bit
integer; {lean}`(none : Option Int)`, a {lit}`datatype mismatch`, for every other value.
For example, the text {lit}`2` gives {lean}`some (2 : Int)` and NULL gives {lean}`(none : Option Int)`. -/
def windowInteger (value : Value) : Option Int :=
  match numericStore value with
  | .integer whole => if fitsInt64Range whole then some whole else none
  | .null | .real _ | .text _ | .blob _ => none

namespace Resolved

/-- The {lit}`LIMIT` of a query with the statement's values: the literal {name}`Query.limit`
without a parameter; for {lit}`LIMIT ?`, the integer of its parameter ({name}`parameterValue`,
{name}`windowInteger`), where a negative integer is no limit. The outer
{lean}`(none : Option (Option Nat))` is a value without an integer. -/
def Query.boundLimit (parameters : List Value) (query : Query) : Option (Option Nat) :=
  match query.limitParameter with
  | none => some query.limit
  | some number => (windowInteger (parameterValue parameters number)).map fun value =>
    if value < 0 then none else some value.toNat

/-- The {lit}`OFFSET` of a query with the statement's values and its bound {lit}`limit`: the literal
{name}`Query.offset` without a parameter; for {lit}`OFFSET ?`, 0 when the {lit}`limit` is 0, because
SQLite then does not read the {lit}`OFFSET`, else the integer of its parameter, where a negative
integer skips no rows. {lean}`(none : Option Nat)` is a value without an integer. -/
def Query.boundOffset (parameters : List Value) (query : Query) (limit : Option Nat) : Option Nat :=
  match query.offsetParameter with
  | none => some query.offset
  | some number =>
    if limit == some 0 then some 0 else (windowInteger (parameterValue parameters number)).map Int.toNat

/-- The query with its window bound to the statement's values, in SQLite's order: SQLite reads the
{lit}`LIMIT` first ({name}`Query.boundLimit`), and the {lit}`OFFSET` only when the {lit}`LIMIT` is
not 0 ({name}`Query.boundOffset`). {lean}`(none : Option Query)` is a {lit}`datatype mismatch`:
a value that SQLite reads is not an integer. The result has no window parameters
({name}`Query.limitParameter` and {name}`Query.offsetParameter` are none), so the readers of
{name}`Query.limit` and {name}`Query.offset` use the bound window. A query without window
parameters is the same query. -/
def Query.bindWindow (parameters : List Value) (query : Query) : Option Query :=
  (query.boundLimit parameters).bind fun limit => (query.boundOffset parameters limit).map fun offset =>
    { query with limit, offset, limitParameter := none, offsetParameter := none }

/-! The source rows of a query (ADR 0013, D5): its sources joined in written order, as
SQLite's nested loop does, from the one row with no cells. A table, also one of the initial database, gives its rows in rowid
order; {lit}`json_each` gives its rows over the values of its arguments on each row so far
(ADR 0012, amendment 5, slice 6d). A {lit}`json_each` call that fails gives no rows here,
and makes the fault of the source {lit}`may`: SQLite reports it when it scans the
source, so the supported-subset check refuses a statement in which it may fail. -/

/-- The rows so far joined with one more source ({name}`QuerySource.joinTable`); none for a table that
the database does not have, a table of the optional initial database {lit}`initial` that it does not have
(none outside a two-state observation), a derived source whose run fails or has uncertain complete rows,
and a pragma whose rows the model does not give ({name}`PragmaRows.rowsOn`). A table of the
initial database never reads {lit}`database`, and a table of {lit}`database` never reads {lit}`initial`. A derived source
uses the statement's indexed evaluator with the enclosing query's cells. The rows of
a {lit}`json_each` source are its rows over each row so far ({name}`joinRow`); resolution
refuses it as the right operand of a right or full join, where this gives the rows of an
inner or left join. -/
def QuerySource.join (context : EvalContext) (database : Database) (initial : Option Database) (state : SourceRows)
    (join : QuerySource) : Option SourceRows :=
  match join.source with
  | .table position => (database.table position).map (QuerySource.joinTable context state join)
  | .rowidTable position => (database.table position).map fun table =>
    let width := table.shape.columns.length + 1
    let rows := table.scanRows.map fun r => r.values ++ [.integer r.rowid]
    { state with
      rows := joinRows context state.width state.rows join width rows state.outer,
      width := state.width + width }
  | .initialTable position => (initial.bind (·.table position)).map (QuerySource.joinTable context state join)
  | .each json path =>
    let results := state.rows.map fun row => (row, Json.eachRows (json.eval context row) (path.map (·.eval context row)))
    let failed := results.any fun (_, result) => match result with
      | .ok _ => false
      | .error _ => true
    some { state with
      rows := results.flatMap (fun (row, result) => joinRow context join eachWidth (result.toOption.getD []) row),
      width := state.width + eachWidth,
      fault := if failed then state.fault.join .may else state.fault }
  | .subquery index width =>
    let run := context.subqueries index state.outer
    if run.fault != .none || run.ending != .done || !run.sourceCertain then none
    else some { state with
      rows := joinRows context state.width state.rows join width run.rows state.outer,
      width := state.width + width }
  | .pragma pragma => (pragma.rowsOn database).map fun rows =>
    { state with
      rows := joinRows context state.width state.rows join pragma.width rows state.outer,
      width := state.width + pragma.width }

/-- The source rows of a query over a database: its sources joined in written order
({name}`QuerySource.join`) from the one row with no cells, which is the source of a query
without {lit}`FROM`; none when a table is missing. The optional {lit}`initial` database is the one that the
sources of the initial origin read; use none outside a two-state observation. -/
def Query.source (context : EvalContext) (query : Query) (database : Database) (initial : Option Database := none) :
    Option SourceRows :=
  query.sources.foldlM (QuerySource.join context database initial) { rows := [[]], width := 0, fault := .none }

/-! The row of a group of an aggregate query (ADR 0030, D5): the row from which the result
columns, {lit}`HAVING` and {lit}`ORDER BY` read their column references. SQLite's documentation
allows "a single arbitrarily chosen row from within the group" (R-62913-19830); the model gives
the row that SQLite reads when its plan reads the source rows in their order. -/

/-- The row of a group that a deciding call ({lit}`Query.deciding`) gives: for {lit}`min` or
{lit}`max`, the first row whose operand value compares equal to the call's result under the
call's collation, or the last row of the group when the operand is NULL on every row, because
SQLite's {lit}`min` and {lit}`max` load the columns on each NULL row until they have a value.
Any other aggregate gives the first row. For example {lit}`max(n)` over the rows
{lit}`(1.0,'a',1), (1,'A',3)` gives the second row. -/
def Aggregate.decidingRow (context : EvalContext) (group : List (List Value)) : Aggregate → List Value
  | call@(.min operand collation) | call@(.max operand collation) =>
    let best := call.eval context group
    if best.isNull then group.getLastD []
    else (group.find? fun row => collation.compare (operand.eval context row) best == .eq).getD (group.headD [])
  | .countRows | .count _ | .sum _ | .avg _ | .jsonGroupArray .. | .jsonGroupObject .. | .groupConcat ..
  | .total _ => group.headD []

/-- The row of a group from which the expressions of an aggregate query read their column
references: the row of the deciding call ({name}`Aggregate.decidingRow`), or the first row of
the group without one. -/
def Query.groupRow (context : EvalContext) (query : Query) (group : List (List Value)) : List Value :=
  match query.deciding with
  | some call => call.decidingRow context group
  | none => group.headD []

end Resolved

/-! The orders in which SQLite may read the rows of one table for the source of an INSERT (ADR 0019,
D4, amended 2026-10-25). A scan without an index reads the rows by rowid, or by primary key for a
{lit}`WITHOUT ROWID` table; a plan that uses an index reads them in the order of the index entries,
which is the key order and then the order of the scan. The model's own run reads the scan order. Another
order can change the rowids that an INSERT assigns, the row that a conflict keeps, the row at which a
source error stops the statement, and {lit}`last_insert_rowid()`. -/

/-- The key terms of every index that SQLite may read a table by, besides its scan: the keys of the
{lit}`PRIMARY KEY` and {lit}`UNIQUE` constraints, which SQLite keeps as indexes, and each index of
the catalog on the table, with its filter when it is a partial index. -/
def Catalog.accessKeys (catalog : Catalog) (position : Nat) (shape : CatalogTable) :
    List (List IndexKey × Option Resolved.Expr) :=
  ((if shape.primaryKey.isEmpty then [] else [shape.primaryKey]) ++ shape.uniqueKeys).map
      (fun positions => ((UniqueKey.ofColumns shape.columns positions).terms, none)) ++
    catalog.filterMap fun object => match object.entry with
      | .index index => if index.table == position then some (index.keys, index.filter) else none
      | .table _ | .view _ | .trigger _ => none

/-- The value of a key term over the values of a row. -/
def IndexKey.valueOf (key : IndexKey) (values : List Value) : Value :=
  match key.term with
  | .column position => values.getD position .null
  | .expression expression => expression.eval (Resolved.EvalContext.plain 0) values

/-- The rows in the order of an index: the rows that its filter keeps, stably sorted by the key terms,
each under its direction and collation, and then the other rows in scan order. A partial index
holds only the first group, and SQLite reads it only when no row that it needs is in the second, so
the order of the second group is never read for a needed row. -/
def Table.indexOrder (rows : List Row) (keys : List IndexKey) (filter : Option Resolved.Expr) : List Row :=
  let held := rows.filter fun row => filter.all fun condition =>
    Resolved.truthy (condition.eval (Resolved.EvalContext.plain 0) row.values)
  let directions := keys.map fun key => (key.descending, key.collation)
  let sorted := Bags.stableSort
    (fun a b => (Resolved.compareSort directions (keys.map (·.valueOf a.values)) (keys.map (·.valueOf b.values))).isLE) held
  sorted ++ rows.filter fun row => !(held.any (·.rowid == row.rowid))

/-- The orders in which SQLite may read the rows of the table at the position, each once: the scan
order first, which is the order of the model's own run ({name}`Belay.Sqlite.Model.Table.scanRows`),
then the order of each index ({name}`Catalog.accessKeys`, {name}`Table.indexOrder`) that differs from
the orders before it. -/
def Table.accessOrders (catalog : Catalog) (position : Nat) (table : Table) : List (List Row) :=
  let scan := table.scanRows
  (scan :: (catalog.accessKeys position table.shape).map fun (keys, filter) => Table.indexOrder scan keys filter).foldl
    (fun found order => if found.any (fun other => other.map (·.rowid) == order.map (·.rowid)) then found else found ++ [order]) []

end Belay.Sqlite.Model
