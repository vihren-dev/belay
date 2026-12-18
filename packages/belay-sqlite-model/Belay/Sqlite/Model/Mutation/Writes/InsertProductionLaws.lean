module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Expressions.InProbeLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedCellLaws
import Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws
import Belay.Sqlite.Model.Query.Eval.SourceLaws
import Belay.Sqlite.Model.Query.Eval.StatementContextLaws
import Belay.Sqlite.Model.Query.Exec
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-! The row added by a plain INSERT and its parameter values (ADR 0017, S6). -/

namespace Belay.Sqlite.Model

/-- For every table without a generated column whose rowid alias is absent or the first column, and
every row whose first cell is an integer: the rows after inserting it are the old rows and one row
with the cells as supplied. The rowid is {name}`LiteralData.newRowid`. Proof sketch: the alias cell
is already the integer rowid and no generated column changes a cell. -/
theorem LiteralData.inserted_plain (table : Table) (first : Int) (rest : List Value)
    (noGenerated : ∀ column ∈ table.shape.columns, column.generated = none)
    (alias : table.shape.rowidAlias = none ∨ table.shape.rowidAlias = some 0) :
    (LiteralData.inserted table [.integer first :: rest]).rows =
      table.rows ++ [⟨LiteralData.newRowid table (.integer first :: rest), .integer first :: rest⟩] := by
  simp only [LiteralData.inserted, LiteralData.insertRow, List.foldl_cons, List.foldl_nil, LiteralData.newCells]
  rw [LiteralData.generatedCells_plain _ _ noGenerated]
  rcases alias with none | some
  · simp [none]
  · have : LiteralData.newRowid table (.integer first :: rest) = first := by
      simp [LiteralData.newRowid, some]
    simp [some, this]

/-- For every clock value, counters, two bound values and two columns: the row that a plain INSERT
with the two parameters supplies is the two bound values, each stored with the affinity of its
column. Proof sketch: the parameters of the context are the bound values. -/
theorem rowsAt_two_parameters (value : Int) (counters : Counters) (database : Database)
    (first second : CatalogColumn) (a b : Value) :
    Resolved.rowsAt (Resolved.statementContext value counters [a, b] database []) [first, second]
      [[.expression (.parameter 1), .expression (.parameter 2)]] =
      [[Value.store first.affinity (boundValue a), Value.store second.affinity (boundValue b)]] := by
  simp [-Resolved.statementContext_nil, Resolved.rowsAt, Resolved.Cell.valueAt, List.zipIdx,
    Resolved.Expr.eval_parameter, parameterValue_eq, Resolved.statementContext_parameters]

/-- For every counters, database and three values: the resolved row of an INSERT of the three
parameters {lit}`?1`, {lit}`?2` and {lit}`?3` into a table with three columns is the one row of
the three values that each column stores under its affinity. Proof sketch: unfold the row, the
cells and the three parameters. -/
theorem rowsAt_three_parameters (value : Int) (counters : Counters) (database : Database)
    (first second third : CatalogColumn) (a b c : Value) :
    Resolved.rowsAt (Resolved.statementContext value counters [a, b, c] database []) [first, second, third]
      [[.expression (.parameter 1), .expression (.parameter 2), .expression (.parameter 3)]] =
      [[Value.store first.affinity (boundValue a), Value.store second.affinity (boundValue b),
        Value.store third.affinity (boundValue c)]] := by
  simp [-Resolved.statementContext_nil, Resolved.rowsAt, Resolved.Cell.valueAt, List.zipIdx,
    Resolved.Expr.eval_parameter, parameterValue_eq, Resolved.statementContext_parameters]

/-- For every table without a generated column whose rowid alias is absent or at one position, every
supplied cells, every rowid and every other position: the cell of the new row at the other position
is the supplied cell. Proof sketch: no generated column changes a cell, and only the alias position
may change to the rowid. -/
theorem LiteralData.newCells_getElem?_of_plain (table : Table) (values : List Value) (rowid : Int)
    (noGenerated : ∀ column ∈ table.shape.columns, column.generated = none)
    {position : Nat} (alias : table.shape.rowidAlias = none ∨ table.shape.rowidAlias = some position)
    {other : Nat} (different : other ≠ position) :
    (LiteralData.newCells table values rowid)[other]? = values[other]? := by
  unfold LiteralData.newCells
  rw [LiteralData.generatedCells_plain _ _ noGenerated]
  rcases alias with none | some
  · simp [none]
  · simp [some, List.getElem?_set_ne (Ne.symm different)]

/-- For every table and every cells: the rows after inserting one row are the old rows and one new
row, whose rowid is {name}`LiteralData.newRowid` and whose cells are {name}`LiteralData.newCells`.
Proof sketch: unfold the insertion of a single row. -/
theorem LiteralData.inserted_single_rows (table : Table) (values : List Value) :
    (LiteralData.inserted table [values]).rows = table.rows ++
      [⟨LiteralData.newRowid table values,
        LiteralData.newCells table values (LiteralData.newRowid table values)⟩] := by
  simp [LiteralData.inserted, LiteralData.insertRow]

/-- For every table and rows, {name}`LiteralData.inserted` keeps the catalog entry of the table.
Proof sketch: induction on the rows; {name}`LiteralData.insertRow` changes only the rows. -/
theorem LiteralData.inserted_shape (table : Table) (rows : List (List Value)) :
    (LiteralData.inserted table rows).shape = table.shape := by
  unfold LiteralData.inserted
  induction rows generalizing table with
  | nil => rfl
  | cons values rest ih => exact (ih _).trans rfl

/-! The productions of a plain scan (ADR 0017, S6; task {lit}`20261027-schema-script-laws`). The query
of an INSERT that only selects columns of one table, with an optional {lit}`WHERE` condition, no fallible
call and no subquery fault, cannot fail. Each order in which SQLite may read the table
({lit}`Table.accessOrders`) gives the rows that the query selects from that order, and no failure. When the
orders give equal rows, the production is certain: one production, with no failure. -/

/-- For every quiet context with certain subquery rows, query of the first source of a table that is no compound and has no ordering,
grouping, aggregation, {lit}`DISTINCT` or window parameter, and no fallible call, database
that has the table at that position, and choice of streaming: if the condition does not have an
{lit}`OR` while the table has several access orders (a condition that SQLite may answer with several
indexes), the productions of the query ({name}`Resolved.Query.productions`) are the rows that the query
selects from each access order of the table ({name}`Table.accessOrders`), each once, with no failure.
Proof sketch: the source rows of the query are the rows of the table in scan order
({name}`Resolved.Query.source_first`); the run over the rows of each order has no fault, mismatch or overflow
({name}`Resolved.Query.run_quiet`; without {lit}`DISTINCT` the settled run is the run,
{name}`Resolved.Query.settledRun_of_settled`), so each order gives its results without a failure. -/
theorem Resolved.Query.productions_scan (context : Resolved.EvalContext) (query : Resolved.Query) (database : Database)
    (position : Nat) (table : Table) (streaming : Bool) (sources : query.sources = [Resolved.QuerySource.first position])
    (single : query.compound = none) (unordered : query.orderBy = [])
    (ungrouped : query.groupBy = []) (noAggregate : query.aggregate = false) (noDistinct : query.distinct = none)
    (limitParameter : query.limitParameter = none) (offsetParameter : query.offsetParameter = none)
    (plain : query.expressions.all (!·.any Resolved.Expr.isFallibleCall) = true)
    (quiet : context.Quiet)
    (certain : context.Certain) (present : database.table position = some table)
    (noChoice : (query.hasOrCondition && decide ((Table.accessOrders database.catalog position table).length > 1)) = false) :
    query.productions context database streaming =
      some (((Table.accessOrders database.catalog position table).map fun order =>
        ({ rows := query.results context (order.map Row.values), failure := none } : SourceProduction)).eraseDups) := by
  have source := Resolved.Query.source_first context query database position table sources present
  unfold Resolved.Query.productions
  rw [source]
  simp only [Option.bind_some, sources, Resolved.QuerySource.first_eq]
  have ordered : query.totallyOrdered context (sourceRows table) = false := by
    exact Resolved.Query.totallyOrdered_of_unordered context _ unordered
  have each : ∀ order : List Row, query.productionOver context
      { rows := order.map Row.values, width := table.shape.columns.length, fault := Fault.none } streaming =
      some { rows := query.results context (order.map Row.values), failure := none } := by
    intro order
    have settled : query.distinctSettled context (order.map Row.values) = true := by
      rw [Resolved.Query.distinctSettled_single _ single
        (Resolved.Query.bindWindow_literal context.parameters query limitParameter offsetParameter)]
      exact Resolved.Query.distinctRecordsCertain_of_none context _ noDistinct
    simp [Resolved.Query.productionOver, Resolved.Query.settledRun_of_settled settled,
      Resolved.Query.run_quiet context quiet certain single limitParameter offsetParameter plain
        (Resolved.Query.fails_of_nonaggregate context _ noAggregate)]
  rw [ordered]
  simp only [single, present, Option.bind_some, unordered, ungrouped, List.isEmpty_nil,
    Bool.not_false, Bool.true_and, Bool.not_true, noChoice, Bool.false_eq_true, ite_false]
  rw [List.mapM_map]
  simp only [Function.comp_def, each]
  have mapped : ∀ orders : List (List Row), orders.mapM
      (fun order => some ({ rows := query.results context (order.map Row.values), failure := none } : SourceProduction)) =
      some (orders.map fun order => { rows := query.results context (order.map Row.values), failure := none }) := by
    intro orders
    induction orders with
    | nil => rfl
    | cons order rest ih => simp [List.mapM_cons, ih]
  rw [mapped]
  rfl

/-- For every quiet context with certain subquery rows, query as in {name}`Resolved.Query.productions_scan`, and database
whose table at that position has one access order, the scan ({name}`Table.accessOrders`), the productions of
the query ({name}`Resolved.Query.productions`) are exactly one: the rows that the query selects from the table in scan
order, with no failure. The production is certain. Proof sketch: {name}`Resolved.Query.productions_scan` with
one order, which has no choice for a condition with {lit}`OR`. -/
theorem Resolved.Query.productions_scan_single (context : Resolved.EvalContext) (query : Resolved.Query)
    (database : Database) (position : Nat) (table : Table) (streaming : Bool)
    (sources : query.sources = [Resolved.QuerySource.first position]) (single : query.compound = none) (unordered : query.orderBy = [])
    (ungrouped : query.groupBy = []) (noAggregate : query.aggregate = false) (noDistinct : query.distinct = none)
    (limitParameter : query.limitParameter = none) (offsetParameter : query.offsetParameter = none)
    (plain : query.expressions.all (!·.any Resolved.Expr.isFallibleCall) = true) (quiet : context.Quiet)
    (certain : context.Certain)
    (present : database.table position = some table)
    (oneOrder : Table.accessOrders database.catalog position table = [table.scanRows]) :
    query.productions context database streaming =
      some [{ rows := query.results context (sourceRows table), failure := none }] := by
  rw [query.productions_scan context database position table streaming sources single unordered ungrouped
    noAggregate noDistinct limitParameter offsetParameter plain quiet certain present
    (by rw [oneOrder]; simp), oneOrder, Resolved.sourceRows_eq]
  rfl

/-- A source failure retains its error category during insertion.
Proof sketch: inspect each of the three query failure constructors. -/
theorem SourceFailure.toError_eq (failure : SourceFailure) :
    failure.toError = match failure with
      | .datatypeMismatch => .datatypeMismatch
      | .integerOverflow => .integerOverflow
      | .functionError => .functionError := by
  cases failure <;> rfl

end Belay.Sqlite.Model
