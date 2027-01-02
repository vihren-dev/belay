module

import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import BelaySqliteDomain.Expressions.EvaluationLaws
import BelaySqliteDomain.Expressions.InProbeLaws
import BelaySqliteDomain.Forms.FormLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedCellLaws
import Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws
import Belay.Sqlite.Model.Query.Eval.SourceLaws
import Belay.Sqlite.Model.Query.Eval.StatementContextLaws
import Belay.Sqlite.Model.Query.Exec
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import all Belay.Sqlite.Model.Query.Eval.Production

import BelaySqliteDomain.Expressions.StructureLaws
import Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import Belay.Sqlite.Model.Query.Eval.SelectRulesLaws
import Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all BelaySqliteDomain.Expressions.Operations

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
  unfold Resolved.Query.productions Resolved.Query.productionAttempts Resolved.Query.productionAttemptsUsing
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
  simp only [noAggregate, Bool.false_and, Bool.false_eq_true, ite_false]
  rw [ordered]
  simp only [single, present, Option.bind_some, unordered, ungrouped, List.isEmpty_nil,
    Bool.not_false, Bool.true_and, Bool.not_true, noChoice, Bool.false_eq_true, ite_false]
  simp only [bind, Option.bind, List.mapM_map]
  simp only [Function.comp_def, each, id_eq]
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

namespace Resolved

/-- An empty supporting scan has no fault or uncertainty, for every outer row.
Proof sketch: the scan has no records, so every cut of its window is certain.
The expressions have neither fallible calls nor subquery references. -/
private theorem quietInner (db : Database) (q : Query) (safe : q.emptyInner db)
    (ctx : EvalContext) (outer : List Value) :
    let run := q.subqueryRun ctx db outer
    run.fault = .none ∧ run.firstCertain = true ∧ run.rowsCertain = true := by
  obtain ⟨scan, nested⟩ := Bool.and_eq_true _ _ |>.mp safe
  unfold Query.emptyScan at scan
  split at scan <;> try contradiction
  rename_i p sources
  cases present : db.table p with
  | none => simp [present] at scan
  | some t =>
    simp only [present, Option.any_some, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none,
      Bool.not_eq_true', beq_iff_eq] at scan
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨empty, single⟩, order⟩, group⟩, agg⟩, distinct⟩, lp⟩, op⟩, lim⟩, off⟩, plain⟩ := scan
    have rows : sourceRows t = [] := by
      have zero : t.scanRows = [] := by simpa [empty] using t.scanRows_perm.length_eq
      simp [sourceRows_eq, zero]
    have source := Query.sourceAfter_first ctx db none q p t outer (by rwa [QuerySource.first_eq]) present
    simp only [rows, List.map_nil] at source
    have clean (row : List Value) (e : Expr) (mem : e ∈ q.expressions) :
        (e.evaluate ctx row).2 = .none := by
      have a := List.all_eq_true.mp plain e mem
      have b := List.all_eq_true.mp nested e mem
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at a b
      exact Expr.fault_without_subqueries ctx row e a b.2
    have short : (q.uniqueRecords ctx []).length ≤ 1 := by
      have zero := congrArg List.length (Query.uniqueRecords_outputs_plain ctx single distinct agg [])
      simp [filtered] at zero
      simp [zero]
    rw [Query.subqueryRun_of_faultless ctx db outer none single lp op source rfl plain
      (fun r _ => clean r) (Query.fails_of_nonaggregate ctx [] agg) (by simp [Query.distinctRowsCertain, distinct])]
    simp [Query.windowCertain_of_short ctx off short, Query.distinctRecordsCertain_of_none ctx [] distinct]
    exact Or.inr (by simp [Query.headCertain, recordsCertain, recordsCertainOf, agg])

/-- Every empty base scan accepted by {name}`Query.emptyScan` has exactly one
production without rows or failures when all its supporting scans pass
{name}`Query.emptyInner`. This holds for all clocks, counters, parameters
and both collection policies. Proof sketch: each supporting scan is quiet
and certain. Every index order permutes an empty list. Apply the single
order rule and evaluate the projection on that list. -/
theorem Query.productions_empty (db : Database) (q : Query) (subs : List Query)
    (scan : q.emptyScan db) (safe : subs.all (Query.emptyInner db)) (clock : Int)
    (counters : Counters) (params : List Value) (streaming : Bool) :
    q.productions (statementContext clock counters params db subs) db streaming =
      some [{ rows := [], failure := none }] := by
  let ctx := statementContext clock counters params db subs
  have quiet (idx : Nat) (outer : List Value) :
      let run := ctx.subqueries idx outer
      run.fault = .none ∧ run.firstCertain = true ∧ run.rowsCertain = true := by
    cases subs with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons hd tl =>
      simp only [ctx, statementContext, List.length_cons, subqueryContext]
      cases found : (hd :: tl)[idx]? with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some inner =>
        exact quietInner db inner (List.all_eq_true.mp safe inner (List.mem_of_getElem? found)) _ outer
  unfold Query.emptyScan at scan
  split at scan <;> try contradiction
  rename_i p sources
  cases present : db.table p with
  | none => simp [present] at scan
  | some t =>
    simp only [present, Option.any_some, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none,
      Bool.not_eq_true', beq_iff_eq] at scan
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨empty, single⟩, order⟩, group⟩, agg⟩, distinct⟩, lp⟩, op⟩, lim⟩, off⟩, plain⟩ := scan
    have zero : t.scanRows = [] := by simpa [empty] using t.scanRows_perm.length_eq
    have one : Table.accessOrders db.catalog p t = [t.scanRows] := by
      apply Table.accessOrders_single
      intro access _
      rw [zero]
      have perm := Table.indexOrder_perm [] access.1 access.2 (by simp)
      simp [List.Perm.eq_nil perm]
    rw [Query.productions_scan_single ctx q db p t streaming (by rwa [QuerySource.first_eq])
      single order group agg distinct lp op plain (fun i r => (quiet i r).1) (fun i r => (quiet i r).2)
      present one, Query.results_plain_unordered ctx single distinct agg order off lim]
    simp [sourceRows_eq, zero, filtered]

end Resolved

end Belay.Sqlite.Model
