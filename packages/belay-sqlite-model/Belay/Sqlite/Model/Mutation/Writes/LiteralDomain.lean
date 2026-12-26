module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-! The rows that the query of an INSERT produces and the failure that ends them (ADR 0019, D4,
amended 2026-10-25; task {lit}`20261024-table-rebuild`). SQLite runs an independent query as a
coroutine that the INSERT pulls from, so a row is written before the next row is read. A query that
reads the written table, an INSERT trigger and {lit}`RETURNING` make SQLite collect the whole query
in a temporary table first ({lit}`useTempTable` of {lit}`sqlite3Insert`). So a source failure after
some rows either follows their writes or happens before any write.

The model describes the orders that it can state. A query with a total {lit}`ORDER BY` has one
order. A query of one table without {lit}`ORDER BY` has the orders of
{name}`Belay.Sqlite.Model.Table.accessOrders`. A query of this kind that is neither of these has an
order that SQLite chooses, and the model describes it only when it gives at most one row. -/

/-- The errors that the query of an INSERT can end its production with: a datatype mismatch, an
integer overflow, and the error of a function. None of them is a constraint error. -/
inductive SourceFailure where
  /-- A datatype mismatch of a query. -/
  | datatypeMismatch
  /-- An integer overflow of a query. -/
  | integerOverflow
  /-- The error of a function call of a query. -/
  | functionError
  deriving DecidableEq

/-- The error of the statement for a failure of its query. -/
def SourceFailure.toError : SourceFailure → ExecutionError
  | .datatypeMismatch => .datatypeMismatch
  | .integerOverflow => .integerOverflow
  | .functionError => .functionError

/-- The rows that a query produces and the failure that follows them: the rows that the INSERT
receives before the query fails, in order, and the error that ends the production, none for a query
that ends normally. For example, a query that gives two rows and then fails with an integer overflow is
{lean}`({ rows := [[.integer 1], [.integer 2]], failure := some .integerOverflow } : SourceProduction)`. -/
structure SourceProduction where
  /-- The rows before the failure, or all rows. -/
  rows : List (List Value)
  /-- The error that stops the production after {lit}`rows`, or none. -/
  failure : Option SourceFailure
  deriving DecidableEq

namespace Resolved

/-- The value of an INSERT cell in an evaluation context, for a column of the affinity: a value
cell is its value, which resolution stored already; an expression cell is the value of its
expression in the context, which reads no column, stored with the affinity
({name}`Value.store`). -/
def Cell.valueAt (context : EvalContext) (affinity : Affinity) : Cell → Value
  | .value stored => stored
  | .expression term => Value.store affinity (term.eval context [])

/-- The rows of an INSERT in an evaluation context: each cell's value ({name}`Cell.valueAt`) for the
affinity of its column; a cell past the last column has BLOB affinity. -/
def rowsAt (context : EvalContext) (columns : List CatalogColumn) (rows : List (List Cell)) : List (List Value) :=
  rows.map fun row => row.zipIdx.map fun (cell, index) =>
    cell.valueAt context ((columns[index]?.map CatalogColumn.affinity).getD .blob)

/-- Whether no expression cell of the rows of an INSERT may fail in the statement's context,
over the row without cells that SQLite evaluates them over: a subquery that it names has a
value that the model describes ({name}`Fault.may` otherwise). -/
def cellsReady (context : EvalContext) (rows : List (List Cell)) : Bool :=
  !anyMayFail context [[]] (rows.flatten.filterMap Cell.expression?)

/-! Storage, collection and transfer of INSERT SELECT source rows (ADR 0019, D4). -/

/-- The value of a cell of INSERT from a query for the column of the affinity, over one row of the
query: a result column of the row stored with the affinity ({name}`Value.store`), or a cell that does
not read the query ({name}`Cell.valueAt`). -/
def SourceCell.valueOver (context : EvalContext) (affinity : Affinity) (row : List Value) :
    SourceCell → Value
  | .source column => Value.store affinity (row.getD column .null)
  | .cell fixed => fixed.valueAt context affinity

/-- Whether SQLite collects the rows of the query before it writes the first one: the query or a
subquery reads the written table, a trigger of INSERT on the table exists, or the INSERT has
{lit}`RETURNING`, which SQLite runs as a trigger. -/
def Statement.collectsSource (target : Nat) (query : Query) (subqueries : List Query)
    (returning : List (Expr × String)) (rules : Option WriteRules) : Bool :=
  query.readsTable target || subqueries.any (·.readsTable target) || !returning.isEmpty ||
    rules.any fun rules => rules.programs.any fun program => program.table == target && program.event == .insert

/-- The production of a query over the source rows, in one order of reading them: a query that
cannot fail gives its rows ({name}`Query.settledRun`, which refuses a {lit}`SELECT DISTINCT` whose
kept records SQLite's plan chooses). A failure that SQLite finds before it gives a row is
a production without rows: a window value that is no integer, the overflow of an aggregate without
{lit}`GROUP BY`, which SQLite computes after all rows, and a failing query without {lit}`FROM`. A
query that {name}`Query.scansRows` (after the binding of its window) and fails in one row gives the rows before that row when
{lit}`streaming`, else none, because SQLite then collects all rows first. A fault that the model does not describe is none,
and so is a fault of reading the source rows themselves ({name}`SourceRows.fault`). -/
def Query.productionOver (context : EvalContext) (query : Query) (source : SourceRows) (streaming : Bool) :
    Option SourceProduction :=
  let run := query.settledRun context source.rows
  if source.fault != .none then none
  else if run.mismatch then some { rows := [], failure := some .datatypeMismatch }
  else if run.overflow then (if query.groupBy.isEmpty then some { rows := [], failure := some .integerOverflow } else none)
  else if run.fault == .must then some { rows := [], failure := some .functionError }
  else if run.fault == .none then some { rows := run.rows, failure := none }
  else if query.filter.any (·.mayFailOn context []) then none
  else match query.bindWindow context.parameters with
    | none => none
    | some bound =>
      if !bound.scansRows then none else
      let faults := source.rows.map (bound.rowFault context)
      if faults.any (· == .may) then none
      else match faults.findIdx? (· == .must) with
        | none => none
        | some failing =>
          let before := (bound.run context (source.rows.take failing)).rows
          let reached := match bound.limit with | some limit => limit ≤ before.length | none => false
          if bound.limit == some 0 || reached then some { rows := before.take (bound.limit.getD before.length), failure := none }
          else some { rows := if streaming then before else [], failure := some .functionError }

/-- The productions of the query of an INSERT over the database, each once, the first being the
model's own run: one for each order in which SQLite may read the rows
({name}`Table.accessOrders`), or one for a total {lit}`ORDER BY`. With {lit}`streaming` false, SQLite
collects the rows before it writes any ({name}`Query.productionOver`). None when the model
does not describe the query: its failure, or its order when it gives more than one row. -/
def Query.productions (context : EvalContext) (query : Query) (database : Database)
    (streaming : Bool) : Option (List SourceProduction) :=
  (query.source context database).bind fun source =>
    let single := fun (production : SourceProduction) => some [production]
    match query.sources, query.compound with
    | [{ source := .table position, .. }], none =>
      (database.table position).bind fun table =>
        let orders := Table.accessOrders database.catalog position table
        let ordered := query.totallyOrdered context source.rows
        let free := query.orderBy.isEmpty && query.groupBy.isEmpty && !(query.hasOrCondition && orders.length > 1)
        if !ordered && !free then (query.productionOver context source streaming).bind fun production =>
          if production.rows.length ≤ 1 then single production else none
        else
          ((if ordered then [source] else orders.map fun order => { source with rows := order.map Row.values }).mapM
            fun candidate => query.productionOver context candidate streaming).map (·.eraseDups)
    | _, _ => (query.productionOver context source streaming).bind fun production =>
      if production.rows.length ≤ 1 || query.totallyOrdered context source.rows then single production else none

/-- Cells supplied by the target table, including expression defaults, rather
than the SELECT. An INSERT with no omitted cells has none. -/
def fixedCells (cells : List SourceCell) : List Cell :=
  cells.filterMap fun | .cell fixed => some fixed | .source _ => none

/-- A sufficient test for an empty INSERT source. A plain scan of an empty
base table has one possible order and produces no rows. An aggregate such
as {lit}`count(*)` can still produce a row, so exclude aggregates. -/
def Query.emptyScan (db : Database) (q : Query) : Bool :=
  match q.sources with
  | [⟨.inner, .table p, none⟩] =>
    (db.table p).any (·.rows.isEmpty) &&
    q.compound.isNone && q.orderBy.isEmpty && q.groupBy.isEmpty &&
    !q.aggregate && q.distinct.isNone && q.limitParameter.isNone && q.offsetParameter.isNone &&
    q.limit.isNone && q.offset == 0 && q.expressions.all (!·.any Expr.isFallibleCall)
  | _ => false

/-- An empty supporting scan with no nested or timed expressions. For
example, the empty right side of an IN subquery needs no clock. -/
def Query.emptyInner (db : Database) (q : Query) : Bool :=
  q.emptyScan db && q.expressions.all (fun e => !e.readsClock && !e.any Expr.namesSubquery)

end Resolved

/-- The full rows that an INSERT from a query writes for the rows of a production, in table order
({name}`Resolved.SourceCell.valueOver`). -/
def insertSelectRows (context : Resolved.EvalContext) (columns : List CatalogColumn) (cells : List Resolved.SourceCell)
    (rows : List (List Value)) : List (List Value) :=
  rows.map fun row => cells.zipIdx.map fun (cell, index) =>
    cell.valueOver context ((columns[index]?.map CatalogColumn.affinity).getD .blob) row

/-- The rowids of the source rows when SQLite may copy the rows of the query by its transfer
optimization ({lit}`xferOptimization` of {lit}`sqlite3Insert`), else none. The optimization applies to
a statement of the form {lit}`INSERT INTO t SELECT * FROM s`: no column list, no filter, no window, no
grouping, one other table as the source, and no trigger or key rule. When the written table has an
index and no rowid alias, SQLite then writes each row under the rowid that it has in the source,
which the model does not describe ({lit}`insertSelectTransferReady`). The model takes every query of
this form that fills each column in order from the columns of the source in order, also one that lists
those columns, as a candidate; a query with another result column, such as {lit}`abs(x)`, is not one. -/
def insertSelectTransferRowids (target : Nat) (cells : List Resolved.SourceCell) (query : Resolved.Query) (table : Table)
    (database : Database) (rules : Option Resolved.WriteRules)
    (sourceImage : Database := database) : Option (List Int) :=
  match query.sources with
  | [{ source := .table position, .. }] =>
    if position != target && rules.isNone && !table.shape.withoutRowid && table.shape.rowidAlias.isNone &&
        !(database.catalog.accessKeys target table.shape).isEmpty && query.filter.isNone && !query.aggregate &&
        query.compound.isNone && query.distinct.isNone && query.orderBy.isEmpty && query.limit.isNone &&
        query.limitParameter.isNone && query.offset == 0 && query.offsetParameter.isNone &&
        cells == (List.range table.shape.columns.length).map Resolved.SourceCell.source &&
        query.columns == (List.range table.shape.columns.length).map fun position => .scalar (.column position) then
      (sourceImage.table position).map fun source => source.scanRows.map (·.rowid)
    else none
  | _ => none

/-! Where each unique key of a table comes from, and which of several keys that fail SQLite
names. SQLite 3.51 checks the keys of a row in this order (measured with the {lit}`sqlite3`
shell):

* the rowid alias (an {lit}`INTEGER PRIMARY KEY`);
* the indexes of {lit}`CREATE UNIQUE INDEX`, the newest first;
* the PRIMARY KEY and UNIQUE constraints of {lit}`CREATE TABLE`, in the reverse of their written
  order;
* the keys declared {lit}`ON CONFLICT REPLACE` after all others, also when the statement's
  algorithm overrides REPLACE. The rowid alias is the exception: declared REPLACE, it comes
  after all others only when REPLACE applies; with {lit}`INSERT OR FAIL` or {lit}`INSERT OR ABORT`
  it comes first. For {lit}`ip(id INTEGER PRIMARY KEY ON CONFLICT REPLACE, u UNIQUE)`, a plain
  INSERT that repeats both names {lit}`ip.u`, and {lit}`INSERT OR FAIL` names {lit}`ip.id`.

The catalog does not keep the place of a PRIMARY KEY that is not the rowid alias among the UNIQUE
constraints, so for such a key the choice has two candidates. -/

/-- Where a unique key of a table comes from. For example, the second UNIQUE constraint of a
table is {lean}`KeySource.unique 1`. -/
inductive KeySource where
  /-- The PRIMARY KEY of the table. -/
  | primaryKey
  /-- The UNIQUE constraint at the position, in written order ({name}`CatalogTable.uniqueKeys`). -/
  | unique (written : Nat)
  /-- The unique index at the catalog position. -/
  | index (position : Nat)
  deriving Repr, DecidableEq

/-- The source of a catalog object at its position, when it is a unique index on the table at
{lit}`table`; none for every other object. -/
def indexSource (table : Nat) : CatalogObject × Nat → Option KeySource
  | ({ entry := .index index, .. }, place) => if index.table == table && index.unique then some (.index place) else none
  | ({ entry := .table _, .. }, _) | ({ entry := .view _, .. }, _) | ({ entry := .trigger _, .. }, _) => none

/-- The source of each key of {name}`Catalog.uniqueKeys` of the table at the position, in the
same order: the PRIMARY KEY when there is one, the UNIQUE constraints, and the unique indexes on
the table in catalog order. -/
def Catalog.keySources (catalog : Catalog) (position : Nat) (table : CatalogTable) : List KeySource :=
  (if table.primaryKey.isEmpty then [] else [.primaryKey]) ++ (List.range table.uniqueKeys.length).map .unique ++
    catalog.zipIdx.filterMap (indexSource position)

/-- Whether the table declares the key of the source {lit}`ON CONFLICT REPLACE`. A unique index
has no such clause. -/
def CatalogTable.declaredReplace (table : CatalogTable) : KeySource → Bool
  | .primaryKey => table.primaryKeyAlgorithm == some .replace
  | .unique written => (table.uniqueAlgorithms[written]?).join == some .replace
  | .index _ => false

/-- The keys, among the failing positions of one group, that SQLite may name: the newest failing
unique index when one fails; otherwise the last failing UNIQUE constraint in written order and
the failing PRIMARY KEY, whose place among them the catalog does not keep. -/
def pickKeys (sources : List KeySource) (group : List Nat) : List Nat :=
  match (group.filter fun index => sources[index]? matches some (.index _)).getLast? with
  | some newest => [newest]
  | none => ((group.filter fun index => sources[index]? matches some (.unique _)).getLast?).toList ++
      group.filter fun index => sources[index]? == some .primaryKey

/-- The positions of the failing keys (in {name}`Catalog.uniqueKeys`) that SQLite may name for
one row, from their sources ({name}`Catalog.keySources`):

* the PRIMARY KEY alone when the table has a rowid alias and the PRIMARY KEY fails;
* otherwise {name}`pickKeys` of the keys that the table does not declare REPLACE
  ({name}`CatalogTable.declaredReplace`), and when none of them fails, of the REPLACE keys.

For example, for a table {lit}`(a UNIQUE, b UNIQUE)` whose keys both fail, it is
{assert}`keyCandidates [.unique 0, .unique 1] { columns := [] } [0, 1] = [1]`. -/
def keyCandidates (sources : List KeySource) (table : CatalogTable) (failing : List Nat) : List Nat :=
  let primary := failing.filter fun index => sources[index]? == some .primaryKey
  if table.rowidAlias.isSome && !primary.isEmpty then primary else
  match pickKeys sources (failing.filter fun index => !(sources[index]?.any table.declaredReplace)) with
  | [] => pickKeys sources (failing.filter fun index => sources[index]?.any table.declaredReplace)
  | chosen@(_ :: _) => chosen

/-! The test of a row that the row engine writes (ADR 0022, D3, slice 4, owner decision M of the
status file, finding 16). A row that fails the test is not written: the engine ends the statement as
not described. The test is one Boolean, and a lemma says that it holds exactly when the row has the
four facts that the Admitted atoms "rowids in range", "rows wide", "rows stored" and "rows aliased"
need of a row. -/

namespace LiteralData

/-- Whether a row that is written to a table with the catalog entry is admitted: its rowid is in the
signed 64-bit range ({name}`boundedInteger`), it has one cell for each column, each cell is in the
stored form of its column ({name}`storedForm`), and the cell of the rowid alias, when the entry has
one, is the integer rowid. -/
def rowAdmitted (shape : CatalogTable) (row : Row) : Bool :=
  boundedInteger row.rowid && row.values.length == shape.columns.length &&
    (shape.columns.zip row.values).all (fun (column, value) => storedForm column.affinity value) &&
    shape.rowidAlias.all fun position => row.values[position]? == some (.integer row.rowid)

/-! A closed literal-DML domain over column positions. Admission is a proof
obligation, separate from native constraint failures. Unmodeled coercions and
comparisons are never SQL errors. Writes carry the unique keys of their table
({name}`Belay.Sqlite.Model.UniqueKey`), which resolution computes from the catalog. -/

/-- Whether two rows conflict on a key: the key applies to both ({name}`keyApplies`), and
for each term both values are key cells that conflict under its collation
({name}`keyCellsEqual`). A missing
or NULL value makes the comparison false, so two rows with a NULL in a key never
conflict, as in SQLite. An empty key compares equal vacuously. -/
def keyEqual (key : UniqueKey) (first second : Row) : Bool :=
  keyApplies key first && keyApplies key second &&
    key.terms.all fun term => match termValue first term.term, termValue second term.term with
      | some a, some b => keyCellsEqual a b term.collation
      | _, _ => false

/-- Reject each row that compares equal under {name}`keyEqual` to a later row.
Preserve duplicate NULL-containing keys because those comparisons are false.
An empty row list satisfies the check for any key. -/
def uniqueRows (key : UniqueKey) : List Row → Bool
  | [] => true
  | row :: rest => !(rest.any (keyEqual key row)) && uniqueRows key rest

/-- Whether every cell of a row fits its column's type in a {lit}`STRICT` table
({name}`StrictType.fits`); a column without a strict type takes every value. -/
def typesFit (shape : CatalogTable) (row : Row) : Bool :=
  (shape.columns.zip row.values).all fun (column, value) => column.strictType.all (·.fits value)

/-- Check that no NOT NULL column holds NULL in a row of the table. It inspects only zipped
column/cell pairs; row width is a separate fact ({lit}`Table.RowsWide`). A table with no rows
passes. -/
def notNullRows (table : Table) : Bool :=
  table.rows.all fun row => (table.shape.columns.zip row.values).all
    fun (column, value) => !column.notNull || value != .null

/-- Check that every row of the table satisfies {name}`typesFit`. A table with no rows passes. -/
def typedRows (table : Table) : Bool := table.rows.all (typesFit table.shape)

/-- Check that every row of the table satisfies {name}`checksHold`. A table with no rows passes. -/
def checkedRows (table : Table) : Bool := table.rows.all (checksHold table.shape)

/-- Check that no two rows of the table conflict on any of the given keys ({name}`uniqueRows`).
With no keys, or with at most one row, it passes. -/
def keysUnique (keys : List UniqueKey) (table : Table) : Bool := keys.all fun key => uniqueRows key table.rows

/-- Check NOT NULL cells ({name}`notNullRows`), the types of a {lit}`STRICT` table
({name}`typedRows`), the CHECK constraints of every row ({name}`checkedRows`), and the pairwise
uniqueness of every given key ({name}`keysUnique`). Row width is checked separately. A table with
no rows satisfies them all. In the admitted domain these checks represent ABORT constraints,
rather than admission restrictions. The facts of a valid database ({lit}`Database.Valid`) are
stated with the same four checks. -/
def constraints (keys : List UniqueKey) (table : Table) : Bool :=
  notNullRows table && typedRows table && checkedRows table && keysUnique keys table

/-- Require {name}`constraints` on the table before a write: its NOT NULL cells and its
unique keys hold. SQLite guarantees them for every table that it stores. -/
def tableReady (keys : List UniqueKey) (table : Table) : Bool :=
  constraints keys table

/-- Return 1 for no rows, otherwise one more than the largest stored rowid,
even when that largest rowid is negative; {assert}`nextRowid [] = 1`.
SQLite's random-search branch at the maximum rowid requires separate admission. -/
def nextRowid (rows : List Row) : Int :=
  match rows with
  | [] => 1
  | first :: rest => (rest.foldl (fun largest row => max largest row.rowid) first.rowid) + 1

/-- The rowid of a new row with the supplied cells: its rowid alias cell when the table
has an alias and the cell is an integer; otherwise {name}`nextRowid`, as for a table
without an alias or a NULL alias. -/
def newRowid (table : Table) (values : List Value) : Int :=
  match table.shape.rowidAlias.bind (values[·]?) with
  | some (.integer value) => value
  | some .null | some (.real _) | some (.text _) | some (.blob _) | none => nextRowid table.rows

/-- The raw scalar shared by generation during writes and ADD COLUMN. The caller applies
the declared affinity. Resolution excludes clock reads and other external dependencies. -/
def generatedValue (expression : Resolved.Expr) (cells : List Value) : Value :=
  expression.eval (.plain 0) cells

/-- The cells of a row with its generated columns computed (ADR 0014, D5): each generated
cell is the value of its expression over the cells, stored with the column's affinity. One
pass per generated column settles a generated column that reads another, as resolution
admits no loop; every other cell stays. A table without generated columns keeps the cells. -/
def generatedCells (columns : List CatalogColumn) (values : List Value) : List Value :=
  let generated := columns.zipIdx.filterMap fun (column, position) =>
    column.generated.map fun how => (position, column.affinity, how.expression)
  generated.foldl (fun cells _ => generated.foldl (fun cells (position, affinity, expression) =>
    cells.set position (Value.store affinity (generatedValue expression cells))) cells) values

/-- The cells of a new row with the rowid: the alias cell, if the table has an alias, is
the integer rowid, so a NULL alias takes the new rowid; then the generated columns are
computed ({name}`generatedCells`); other cells stay. -/
def newCells (table : Table) (values : List Value) (rowid : Int) : List Value :=
  generatedCells table.shape.columns (match table.shape.rowidAlias with
    | some position => values.set position (.integer rowid)
    | none => values)

/-- Whether the supplied cells give a rowid alias that SQLite refuses with
{lit}`datatype mismatch`: the table has an alias and its cell is neither NULL nor an
integer. Without an alias no cells do. -/
def aliasMismatch (shape : CatalogTable) (values : List Value) : Bool :=
  match shape.rowidAlias.bind (values[·]?) with
  | some (.real _) | some (.text _) | some (.blob _) => true
  | some .null | some (.integer _) | none => false

/-- Append one row with {name}`newRowid` and {name}`newCells` of the supplied cells.
Retain columns, keys and old row order; this function accepts any supplied value list. -/
def insertRow (table : Table) (values : List Value) : Table :=
  let rowid := newRowid table values
  { table with rows := table.rows ++ [{ rowid, values := newCells table values rowid }] }

/-- Append the rows in order with {name}`insertRow`, as one INSERT with several
VALUES rows does. No rows leave the table unchanged. -/
def inserted (table : Table) (rows : List (List Value)) : Table := rows.foldl insertRow table

/-- Whether the rowid alias of a table, if it has one, is a column with INTEGER affinity:
{name}`newCells` then writes an integer in stored form. SQLite declares every alias
{lit}`INTEGER`, so every table that it stores passes. Without an alias it passes. -/
def aliasReady (shape : CatalogTable) : Bool :=
  shape.rowidAlias.all fun position => (shape.columns[position]?).any (·.affinity == .integer)

/-- Require {name}`tableReady` before the write, {name}`aliasReady`, one value per column
in each row, {name}`storedForm` on every column/value pair, and a bounded rowid for
every row of the table with the rows inserted ({lit}`result`, which the execution
computes: {name}`inserted`). This admits evaluation; the inserted table's constraint truth
is checked separately. -/
def insertReady (keys : List UniqueKey) (table : Table) (rows : List (List Value)) (result : Table) : Bool :=
  tableReady keys table && aliasReady table.shape &&
  rows.all (fun values => values.length == table.shape.columns.length &&
    (table.shape.columns.zip values).all (fun (column, value) => storedForm column.affinity value)) &&
  result.rows.all (fun row => boundedInteger row.rowid)

end LiteralData

/-! The facts of a valid database (ADR 0022, D1 and D2): the declared constraints hold. Each
fact is stated with the functions that the model's writes check ({lit}`LiteralData.constraints`),
so a valid database is one that the writes accept. {lit}`Database.Valid` bundles them with the
facts of an admitted database. SQLite keeps them for the databases that it writes with its
statements, but not after a pragma or a file that bypasses them, so {lit}`Database.Admitted`,
not {lit}`Database.Valid`, admits a database. The checks are in {lit}`ConstraintCheckLaws`. -/

/-- For the given table: every row satisfies every CHECK constraint of the table
({name}`CatalogTable.allChecks`), which means that its condition is not false on the row
({name}`LiteralData.checkHolds`; NULL passes). A table without CHECK constraints or without rows
satisfies it. -/
def Table.ChecksHold (table : Table) : Prop :=
  ∀ row ∈ table.rows, ∀ check ∈ table.shape.allChecks, LiteralData.checkHolds row check = true

/-- For the given keys and table: for every key, no two rows of the table, in either order of
the list, conflict on it ({name}`LiteralData.keyEqual`). Two rows with a NULL in the key do not
conflict, nor do two rows of a partial index whose filter is false or NULL for one of them.
With no keys or with at most one row it holds. -/
def Table.KeysUnique (keys : List UniqueKey) (table : Table) : Prop :=
  ∀ key ∈ keys, table.rows.Pairwise fun first second => LiteralData.keyEqual key first second = false

/-- For the given database: every table satisfies {name}`Table.ChecksHold`. -/
-- The public Decidable instance must reduce this predicate to EveryTable without a proof cast.
@[expose] def Database.ChecksHold (database : Database) : Prop := database.EveryTable fun _ table => table.ChecksHold

/-- For the given database: every table satisfies {name}`Table.KeysUnique` for its unique keys
in the catalog ({name}`Catalog.uniqueKeys`): its PRIMARY KEY, its UNIQUE constraints and the
unique indexes on it, with their filters, terms and collations. -/
-- The public Decidable instance must reduce this predicate to EveryTable without a proof cast.
@[expose] def Database.KeysUnique (database : Database) : Prop :=
  database.EveryTable fun position table => table.KeysUnique (database.catalog.uniqueKeys position table.shape)

/-- The facts of a valid database under a profile: the facts of an admitted database, and the
declared constraints of every table hold. Foreign-key row references and parent-schema compatibility are separate facts
({lit}`Database.RowReferencesHold` and {lit}`Database.ParentSchemasCompatible`). A claim about every database that SQLite writes with its
statements states it as a hypothesis; it admits no database. -/
structure Database.Valid (profile : Profile) (database : Database) : Prop where
  /-- The database satisfies {name}`Database.Admitted` under the profile. -/
  admitted : database.Admitted profile
  /-- The database satisfies {name}`Database.NotNull`. -/
  notNull : database.NotNull
  /-- The database satisfies {name}`Database.ChecksHold`. -/
  check : database.ChecksHold
  /-- The database satisfies {name}`Database.TypesFit`. -/
  typesFit : database.TypesFit
  /-- The database satisfies {name}`Database.KeysUnique`. -/
  unique : database.KeysUnique

end Belay.Sqlite.Model
