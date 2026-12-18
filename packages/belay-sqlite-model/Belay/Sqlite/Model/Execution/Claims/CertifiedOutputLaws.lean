module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Expressions.ContextLaws
public import Belay.Sqlite.Model.Mutation.Ddl.DerivedColumnTableLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Eval.SimpleQueryAppendLaws
public import Belay.Sqlite.Model.Query.Exec
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Query.Eval.SourceLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputFactsLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Dispatch.DeleteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.QueryRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
import all Belay.Sqlite.Model.Execution.Dispatch.SelectExecutionRuleLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SelectReadinessLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Execution.State.StatementExecutionLaws

public section

set_option doc.verso true

/-! Data facts for one-table scans. Two calm scans can use different filters, result
names and table positions. Their modeled outputs agree if the second table adds cells
to each source row, the filters keep the same rows, and the projections read old cells. -/

namespace Belay.Sqlite.Model
open Resolved

/-- For every database, table position, table, filter, result columns, names and parameters,
suppose the table is at that position and the simple scan is calm. With clock value zero,
empty counter values and no subqueries, all seven checks have known results:
* {name}`Query.described` holds.
* {name}`Query.runOn` gives the table scan and its run in the bound parameter context.
* The run has no window mismatch.
* The run has no overflow.
* The run has no fault.
* {name}`Query.possibleOn` gives one result: the bag of the result rows, in canonical form
  ({name}`Bags.Ranked.canon`).
* {name}`Query.permittedOn` gives no permitted result: the query is not an aggregate query and
  has no {lit}`DISTINCT` ({name}`Query.permittedOn_of_plain`).

Proof sketch: {name}`Connection.SelectReady.of_calm` supplies readiness on the database.
{name}`Connection.queryContext_of_quiet` supplies the parameter context. Unfold the three
query data functions and apply the one-result law for an unordered scan. -/
theorem Resolved.Query.simpleTable_checks {db : Database} {position : Nat} {table : Table}
    {filter : Option Expr} {columns : List Resolved.Output} {names : List String}
    (parameters : List Value) (present : db.table position = some table)
    (calm : (Resolved.Statement.query (Query.simple [QuerySource.first position] filter columns names) []).Calm) :
    let query := Query.simple [QuerySource.first position] filter columns names
    let source : SourceRows := { rows := sourceRows table, width := table.shape.columns.length, fault := .none }
    let run := query.run (EvalContext.bound parameters) source.rows
    query.described 0 {} parameters db [] = true ∧ query.runOn 0 {} parameters db [] = some (source, run) ∧
      run.mismatch = false ∧ run.overflow = false ∧ run.fault = .none ∧
      query.possibleOn 0 {} parameters db [] =
        some [Bags.Ranked.canon
          [Bags.Bag.ofList (query.results (EvalContext.bound parameters) source.rows)]] ∧
      query.permittedOn 0 {} parameters db [] = none := by
  let query := Query.simple [QuerySource.first position] filter columns names
  let source : SourceRows := { rows := sourceRows table, width := table.shape.columns.length, fault := .none }
  let connection : Connection := { state := { database := db } }
  have found : query.source (EvalContext.bound parameters) db = some source :=
    Query.source_first _ _ _ position table (by simp [query, Query.simple_eq]) present
  have covered : query.coveredWith [] = true := by
    simp [query, Query.coveredWith_eq, Query.simple_eq, QuerySource.first_eq, Source.table_isSubquery]
  have ready := Connection.SelectReady.of_calm connection parameters (query := query) calm
    (by simp [query, Query.simple_eq]) (by simp [query, Query.simple_eq]) (by simp [query, Query.simple_eq])
    found (by simp [source]) (Query.overflowOutcome_nonaggregate (by simp [query, Query.simple_eq]) _ _) (by simp [covered])
  change connection.SelectReady 0 parameters query [] source query at ready
  have emptyContext : statementContext 0 {} parameters db [] = EvalContext.bound parameters := by
    rw [statementContext_nil, EvalContext.plain_bound]
  have ctx := Connection.queryContext_of_quiet connection parameters query calm.quiet
  have mismatch := ready.mismatch
  have overflow := ready.overflow
  have fault := ready.fault
  change (query.run (connection.queryContext parameters query []) source.rows).mismatch = false at mismatch
  change (query.run (connection.queryContext parameters query []) source.rows).overflow = false at overflow
  change (query.run (connection.queryContext parameters query []) source.rows).fault = .none at fault
  rw [ctx] at mismatch overflow fault
  have ran : query.runOn 0 {} parameters db [] = some (source, query.run (EvalContext.bound parameters) source.rows) := by
    simp [Query.runOn_eq, emptyContext, found]
  refine ⟨?_, ran, mismatch, overflow, fault, ?_, Query.permittedOn_of_plain (query := query)
    (by simp [query, Query.simple_eq]) (by simp [query, Query.simple_eq])
    (Query.nestedAnswer_nil _ _ _ _ _ (statementContext_aggregates _ _ _ _ _ _))⟩
  · change query.described 0 {} parameters db [] = true
    simp only [Query.described_eq, Query.readyWith_eq, ran, Option.all_some]
    simp (disch := rfl) [ready.plain, Query.readinessWith_eq, source, fault, mismatch, covered,
      Query.overflowOn_of_not_aggregate (query := query) (by simp [query, Query.simple_eq]) (by simp [query, Query.simple_eq])]
    rw [Query.nestedAnswer_nil _ ({ EvalContext.plain 0 with parameters, counters := {} }) _ _ _ (EvalContext.plain_aggregates 0)]
    simp [bne_iff_ne]
  · change query.possibleOn 0 {} parameters db [] = _
    simp (disch := rfl) [Query.possibleOn_eq, emptyContext, found, ready.window,
      Query.possibleResults_unordered (query := query) _ (by simp [query, Query.simple_eq]) (by simp [query, Query.simple_eq]) (by simp [query, Query.simple_eq])]
    rw [Query.nestedAnswer_nil _ (EvalContext.bound parameters) _ _ _ (by rw [EvalContext.bound_eq]; exact EvalContext.plain_aggregates 0)]

/-- At every clock and index on a connection with the specified table, the modeled
output of a calm one-table scan is the bag of its result rows ({name}`Output.bag`) on the table's
scanned rows and bound values. Proof sketch: apply the seven checks of the simple query
to its output at clock value zero and empty counters. -/
theorem resolvedStepOutput_simpleTable (clock : Option Clock) (index : Nat) (connection : Connection)
    (parameters : List Value) {position : Nat} {filter : Option Expr} {columns : List Resolved.Output}
    {names : List String} {table : Table} (present : connection.state.database.table position = some table)
    (calm : (Resolved.Statement.query (Query.simple [QuerySource.first position] filter columns names) []).Calm) :
    let query := Query.simple [QuerySource.first position] filter columns names
    resolvedStepOutput clock index connection parameters (.query query []) =
      Output.bag (query.results (EvalContext.bound parameters) (sourceRows table)) := by
  dsimp only
  rw [resolvedStepOutput_query_at clock index connection parameters _ [] (value := 0)
    (by simp [statementClock, calm.readsClock]) (by simp [calm.counterReads])]
  simp (disch := rfl) [calm.counterReads, Query.simpleTable_checks parameters present calm,
    Query.outputOn,
    dispatchedEffect, queryEffect,
    Output.ofResults_singleton, Bags.Ranked.canon_canon, Output.bag]
  rw [Query.nestedAnswer_nil _ ({ EvalContext.plain 0 with parameters, counters := {} }) _ _ _ (EvalContext.plain_aggregates 0)]

/-- At a common clock and with the same bound values, two calm scans have equal
modeled outputs under the following conditions.

* Each connection has its table at the specified position. Their result names,
  positions and statement indexes can differ.
* The second table's source rows are the first table's source rows with the
  extra cells for each row appended. Every original row has at least the given width.
* The scans have the same result columns, all of which read only below the width.
* On every original row, the second filter on the extended row agrees with the
  first filter on the original row in the bound-parameter context.

Proof sketch: {name}`resolvedStepOutput_simpleTable` computes both outputs as
bags. Apply {name}`Query.simple_results_agree` to the source rows. -/
theorem resolvedStepOutput_simpleTable_agree (clock : Option Clock)
    (before after : Nat) (connection expanded : Connection)
    (parameters : List Value) (beforePosition afterPosition : Nat) (table extended : Table)
    (beforeFilter afterFilter : Option Expr) (columns : List Resolved.Output)
    (beforeNames afterNames : List String) (width : Nat) (extra : List Value → List Value)
    (presentBefore : connection.state.database.table beforePosition = some table)
    (presentAfter : expanded.state.database.table afterPosition = some extended)
    (calmBefore : (Resolved.Statement.query
      (Query.simple [QuerySource.first beforePosition] beforeFilter columns beforeNames) []).Calm)
    (calmAfter : (Resolved.Statement.query
      (Query.simple [QuerySource.first afterPosition] afterFilter columns afterNames) []).Calm)
    (scans : sourceRows extended = (sourceRows table).map fun row => row ++ extra row)
    (wide : ∀ row ∈ sourceRows table, width ≤ row.length)
    (columnsBelow : ∀ column ∈ columns, column.readsBelow width = true)
    (agree : ∀ row ∈ sourceRows table,
      (afterFilter.all fun condition => truthy (condition.eval (EvalContext.bound parameters) (row ++ extra row))) =
        (beforeFilter.all fun condition => truthy (condition.eval (EvalContext.bound parameters) row))) :
    resolvedStepOutput clock before connection parameters
      (.query (Query.simple [QuerySource.first beforePosition] beforeFilter columns beforeNames) []) =
      resolvedStepOutput clock after expanded parameters
        (.query (Query.simple [QuerySource.first afterPosition] afterFilter columns afterNames) []) := by
  rw [resolvedStepOutput_simpleTable clock before connection parameters presentBefore calmBefore,
    resolvedStepOutput_simpleTable clock after expanded parameters presentAfter calmAfter,
    scans, Query.simple_results_agree (EvalContext.bound parameters) (EvalContext.bound_rowFree parameters) (sourceRows table)
      extra [QuerySource.first beforePosition] [QuerySource.first afterPosition] beforeFilter afterFilter columns
      beforeNames afterNames width wide columnsBelow agree]

/-! Reads of a table after a migration that adds a column, backfills it from an expression and registers
triggers (ADR 0017, S6). The laws combine the output agreement of two calm scans with the table that
the migration leaves ({name}`Belay.Sqlite.Model.Database.addDerivedColumn`) and the scan of that table. They
say when a scan has the same output before and after the migration, and what the rows of the
migrated table must satisfy for a moved read. -/

/-- For every connection with an original table, connection whose database is the migrated one, two
simple scans and bound parameters that satisfy the premises below, the scans give the same modeled output,
at any clocks and statement indexes. The premises are:

* The table is at a position inside the rows of the database, has wide aliased rows, key positions and
  columns inside the width, and no generated column. The appended column is not generated, and the
  expression reads only the old columns.
* Both scans use the same table position and result columns. They can use different filters and result names. Both queries are calm, and the result
  columns read only old columns.
* On each original row, with the stored value of the expression appended, the second filter keeps the row
  exactly when the first filter keeps the original row, in the context of the bound parameters.

In plain words, a read that returns old columns keeps its output when its filter is replaced by a filter
that keeps the same rows of the migrated table. The second filter can read the new column. The expression
need not be {lit}`lower` of a column, and the stored column's affinity enters only through the agreement
premise. Proof sketch: the migrated table at the position is {name}`Table.addDerivedColumn`
({name}`Database.table_addDerivedColumn`), its scan appends the stored value to each original row
({name}`sourceRows_addDerivedColumn`), and {name}`resolvedStepOutput_simpleTable_agree` compares the outputs. -/
theorem derivedColumn_lookup_outputs (clock : Option Clock) (before after : Nat)
    (connection migrated : Connection)
    (parameters : List Value) (position : Nat) (table : Table) (column : CatalogColumn) (derived : Resolved.Expr)
    (triggers : List (Identifier × CatalogTrigger)) (beforeFilter afterFilter : Option Expr)
    (columns : List Resolved.Output) (beforeNames afterNames : List String)
    (present : connection.state.database.table position = some table)
    (aligned : position < connection.state.database.rows.length)
    (reached : migrated.state.database =
      connection.state.database.addDerivedColumn position table column derived triggers)
    (wide : table.RowsWide) (aliased : table.RowsAliased)
    (below : derived.readsBelow table.shape.columns.length = true)
    (keysInside : ∀ key ∈ table.shape.primaryKey, key < table.shape.columns.length)
    (plain : ∀ old ∈ table.shape.columns, old.generated = none) (newPlain : column.generated = none)
    (calmBefore : (Resolved.Statement.query
      (Query.simple [QuerySource.first position] beforeFilter columns beforeNames) []).Calm)
    (calmAfter : (Resolved.Statement.query
      (Query.simple [QuerySource.first position] afterFilter columns afterNames) []).Calm)
    (columnsBelow : ∀ output ∈ columns, output.readsBelow table.shape.columns.length = true)
    (agree : ∀ cells ∈ sourceRows table,
      (afterFilter.all fun condition => truthy (condition.eval (EvalContext.bound parameters)
        (cells ++ [Value.store column.affinity (derived.eval (EvalContext.plain 0) cells)]))) =
        (beforeFilter.all fun condition => truthy (condition.eval (EvalContext.bound parameters) cells))) :
    resolvedStepOutput clock before connection parameters
      (.query (Query.simple [QuerySource.first position] beforeFilter columns beforeNames) []) =
      resolvedStepOutput clock after migrated parameters
        (.query (Query.simple [QuerySource.first position] afterFilter columns afterNames) []) :=
  resolvedStepOutput_simpleTable_agree clock before after connection migrated
    parameters position position table (table.addDerivedColumn column derived) beforeFilter
    afterFilter columns beforeNames afterNames table.shape.columns.length
    (fun cells => [Value.store column.affinity (derived.eval (EvalContext.plain 0) cells)])
    present (by rw [reached]; exact Database.table_addDerivedColumn column derived triggers present aligned)
    calmBefore calmAfter (sourceRows_addDerivedColumn table column derived wide aliased below keysInside plain newPlain)
    (fun cells member => Nat.le_of_eq (sourceRows_width wide cells member).symm) columnsBelow agree

/-- For every connection with an original table, connection whose database is the migrated one, scan and
parameters that satisfy the premises of {name}`derivedColumn_lookup_outputs` for one filter that reads only
old columns on both connections, the two scans give the same modeled output, at any clocks and
statement indexes. In plain words, a read of old columns that does not read the new column keeps its output
across the migration: the added column, its backfill and the triggers cannot change it. Proof sketch:
{name}`resolvedStepOutput_simpleTable_agree` at one position with the scan of {name}`Table.addDerivedColumn`. -/
theorem derivedColumn_preserved_outputs (clock : Option Clock) (before after : Nat)
    (connection migrated : Connection) (parameters : List Value) (position : Nat)
    (table : Table) (column : CatalogColumn) (derived : Resolved.Expr) (triggers : List (Identifier × CatalogTrigger))
    (filter : Option Expr) (columns : List Resolved.Output) (names other : List String)
    (present : connection.state.database.table position = some table)
    (aligned : position < connection.state.database.rows.length)
    (reached : migrated.state.database =
      connection.state.database.addDerivedColumn position table column derived triggers)
    (wide : table.RowsWide) (aliased : table.RowsAliased)
    (below : derived.readsBelow table.shape.columns.length = true)
    (keysInside : ∀ key ∈ table.shape.primaryKey, key < table.shape.columns.length)
    (plain : ∀ old ∈ table.shape.columns, old.generated = none) (newPlain : column.generated = none)
    (calm : (Resolved.Statement.query (Query.simple [QuerySource.first position] filter columns names) []).Calm)
    (filterBelow : ∀ condition ∈ filter, condition.readsBelow table.shape.columns.length = true)
    (columnsBelow : ∀ output ∈ columns, output.readsBelow table.shape.columns.length = true) :
    resolvedStepOutput clock before connection parameters
      (.query (Query.simple [QuerySource.first position] filter columns names) []) =
      resolvedStepOutput clock after migrated parameters
        (.query (Query.simple [QuerySource.first position] filter columns other) []) :=
  resolvedStepOutput_simpleTable_agree clock before after connection migrated
    parameters position position table (table.addDerivedColumn column derived) filter filter columns names other
    table.shape.columns.length
    (fun cells => [Value.store column.affinity (derived.eval (EvalContext.plain 0) cells)])
    present (by rw [reached]; exact Database.table_addDerivedColumn column derived triggers present aligned)
    calm (Statement.Calm.simple_names calm other) (sourceRows_addDerivedColumn table column derived wide aliased below keysInside plain newPlain)
    (fun cells member => Nat.le_of_eq (sourceRows_width wide cells member).symm) columnsBelow
    fun row member =>
      Query.filterKeeps_append (EvalContext.bound parameters) (EvalContext.bound_rowFree parameters) row _
        table.shape.columns.length (Nat.le_of_eq (sourceRows_width wide row member).symm) filter filterBelow

end Belay.Sqlite.Model
