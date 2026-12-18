module

public import Belay.Sqlite.Model.Query.Calm.PragmaRun
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Forms.FormLaws
import all Belay.Sqlite.Model.Query.Calm.PragmaRun
import all Belay.Sqlite.Model.Query.Calm.QueryPlainLaws
import all Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import all Belay.Sqlite.Model.Query.Calm.ReadinessLaws
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.ScanLaws
import all Belay.Sqlite.Model.Query.Eval.SelectRulesLaws
import all Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws

public section

set_option doc.verso true

/-! A correlated subquery reads the outer row at a fixed width. The first
table source appends each of its rows to those outer cells in scan order. -/

namespace Belay.Sqlite.Model

namespace Resolved

/-- For every width and outer row, the outer cells that a subquery sees have exactly the width {lit}`outer`. Proof
sketch: the row is cut at the width or filled with NULL up to it; arithmetic on the lengths. -/
theorem outerCells_length (outer : Nat) (outerRow : List Value) : (outerCells outer outerRow).length = outer := by
  simp only [outerCells, List.length_append, List.length_take, List.length_replicate]
  omega

/-- For every width, outer row and position inside the width, the outer cells that a subquery sees have at the
position the cell of the outer row, or NULL past the end of the row. Proof sketch: inside the row the cut keeps the
cell; past the end both sides are NULL. -/
theorem outerCells_getD (outer : Nat) (outerRow : List Value) {key : Nat} (inside : key < outer) :
    (outerCells outer outerRow).getD key .null = outerRow.getD key .null := by
  unfold outerCells
  by_cases within : key < outerRow.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_take]; omega),
      List.getElem?_take_of_lt inside, ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : outerRow.length ≤ key)]
    by_cases past : outerRow.length ≤ outer
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.getElem?_replicate]
      split <;> rfl
    · omega

/-- For every query whose only source is the table at a position as an inner join without a condition, every
outer row, every database with that table, and every optional initial database, the source rows of the query
for the outer row are the rows of the table in scan order, each after the outer cells
({name}`outerCells`), with no fault. Proof sketch: unfold the join of the one source; with
no condition every row of the table joins the one row of outer cells. -/
theorem Query.sourceAfter_first (context : EvalContext) (database : Database) (initial : Option Database)
    (query : Query) (position : Nat) (table : Table) (outerRow : List Value)
    (sources : query.sources = [QuerySource.first position]) (present : database.table position = some table) :
    query.sourceAfter context outerRow database initial =
      some { rows := (sourceRows table).map (fun cells => outerCells query.outer outerRow ++ cells)
             width := (outerCells query.outer outerRow).length + table.shape.columns.length
             fault := .none
             outer := outerCells query.outer outerRow } := by
  simp [Query.sourceAfter, outerCells, sources, List.foldlM, QuerySource.join, QuerySource.first_eq,
    QuerySource.joinTable, joinRows, joinRow, joinMatches, QuerySource.matches, bind, Option.bind, pure, present]

end Resolved

namespace PlainDeleteCoverage

-- The private name occurs in the inherited type of inProjection.
set_option backward.privateInPublic true in
/-- The inner SELECT of an IN test reads one column from one table. -/
private def projection (source column outer : Nat) (name : String) : Resolved.Query :=
  { Resolved.Query.simple [.first source] none [.scalar (.column column)] [name] with outer }

-- The inherited public statement names the private projection. Keep both its
-- type and the helper's private visibility during the module conversion.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- An IN or NOT IN filter over a column and a single-column table scan has no fault on any
outer row when the source table exists. Proof sketch: the inner scan has no fault and its
unlimited window fixes the multiset of values. -/
theorem inProjection (db : Model.Database) (table : Table)
    (clock : Int) (counters : Counters) (parameters : List Value)
    (source column outer lhs : Nat) (name : String) (affinity : Option Affinity) (collation : Collation)
    (negated : Bool) (present : db.table source = some table) (row : List Value) :
    (some (Resolved.Expr.inQuery (.column lhs) 0 affinity collation negated)).toList.any
      (·.mayFailOn (Resolved.statementContext clock counters parameters db [projection source column outer name]) row) = false := by
  let q := projection source column outer name
  let ctx : Resolved.EvalContext := { Resolved.EvalContext.plain clock with parameters, counters }
  have expressions : q.expressions = [.column column] := by
    simp [q, projection, Resolved.Query.expressions_outer, Resolved.Query.simple_expressions,
      Resolved.QuerySource.first_expressions, Resolved.Output.scalar_parts]
  have run := Resolved.Query.subqueryRun_of_faultless ctx db row none (query := q)
    (by simp [q, projection, Resolved.Query.simple_eq])
    (by simp [q, projection, Resolved.Query.simple_eq])
    (by simp [q, projection, Resolved.Query.simple_eq])
    (Resolved.Query.sourceAfter_first ctx db none q source _ row
      (by simp [q, projection, Resolved.Query.simple_eq]) present) rfl
    (by simp [expressions, Resolved.Expr.column_not_fallible])
    (fun r _ e member => by
      rw [expressions] at member
      simp only [List.mem_singleton] at member
      subst e
      exact Resolved.Expr.fault_column _ _ _)
    (by simp [Resolved.Query.fails, q, projection, Resolved.Query.simple_eq])
    (by simp [Resolved.Query.distinctRowsCertain, q, projection, Resolved.Query.simple_eq])
  simp only [Option.toList_some, List.any_cons, List.any_nil, Resolved.Expr.mayFailOn_eq,
    Resolved.Expr.fault_inQuery, Resolved.Expr.fault_column, Resolved.Fault.none_join]
  change ((if (q.subqueryRun ctx db row).rowsCertain then
    (q.subqueryRun ctx db row).fault else .may) != .none || false) = false
  rw [run]
  simp [q, projection, Resolved.Query.simple_eq]
  rfl

end PlainDeleteCoverage

/-! Laws of joined sources (ADR 0012, amendments 2 and 3, "Proofs"; ADR 0013, D5): a query
of one table reads the rows of its table and a query without sources one row with no
cells, every joined row has the width of its sources together, a left or full join keeps
every left row, and a right or full join keeps every row of its source. -/

namespace Resolved

/-- For every evaluation context, query whose only source is a table, as an inner join without a
condition, and every database, the source rows of the query in the context are the rows of its table in rowid order
({name}`sourceRows`), or none when the table is missing: the query of one table is the
special case of a join. -/
theorem Query.source_single (context : EvalContext) (query : Query) (database : Database) (table : Nat)
    (single : query.sources = [{ kind := .inner, source := .table table, condition := none }]) :
    (query.source context database).map (·.rows) = (database.table table).map sourceRows := by
  simp only [Query.source, single, List.foldlM, QuerySource.join]
  cases database.table table with
  | none => rfl
  | some found =>
    simp [QuerySource.joinTable, joinRows, joinRow, joinMatches, QuerySource.matches, bind, Option.bind, pure]

/-- For every evaluation context, query without sources ({lit}`SELECT` without {lit}`FROM`) and
every database, the source is one row with no cells, without a fault. -/
theorem Query.source_none (context : EvalContext) (query : Query) (database : Database) (none_ : query.sources = []) :
    query.source context database = some { rows := [[]], width := 0, fault := .none } := by
  simp only [Query.source, none_, List.foldlM]
  rfl

/-- For every table that satisfies {name}`Table.RowsWide`, every row of {name}`sourceRows` has
one cell per column. Proof sketch: the scanned rows are a permutation of the table's rows
({name}`Belay.Sqlite.Model.Table.scanRows_perm`), each of which has one cell per column. -/
theorem sourceRows_width {table : Table} (wide : table.RowsWide) :
    ∀ cells ∈ sourceRows table, cells.length = table.shape.columns.length := by
  intro cells member
  obtain ⟨row, sorted, rfl⟩ := List.mem_map.mp member
  exact wide.length_eq (table.scanRows_perm.mem_iff.mp sorted)

/-- For every evaluation context, width, left rows of that width, join, and candidate rows of
{lit}`columns` cells each, every row of {name}`joinRows` in the context has the width plus {lit}`columns` cells: a joined
row is a left row followed by a candidate or by NULL padding, or, for a right or full join,
NULL padding of the width followed by a candidate. Proof sketch: a row of the first part has
the width by {name}`joinRow_width`; an added right row is a candidate after the width's
NULLs. Use {name}`sourceRows_width` for the rows of a table with one cell per column. -/
theorem joinRows_width (context : EvalContext) {width : Nat} {left : List (List Value)} {candidates : List (List Value)} {columns : Nat} (join : QuerySource)
    (valid : ∀ cells ∈ candidates, cells.length = columns) (widths : ∀ row ∈ left, row.length = width) :
    ∀ row ∈ joinRows context width left join columns candidates, row.length = width + columns := by
  intro row member
  unfold joinRows at member
  rcases List.mem_append.mp member with joined | added
  · obtain ⟨leftRow, leftMember, joined⟩ := List.mem_flatMap.mp joined
    exact joinRow_width context join valid (widths leftRow leftMember) row joined
  · cases kind : join.kind <;> simp only [kind, List.not_mem_nil] at added
    all_goals
      obtain ⟨cells, unmatched, rfl⟩ := List.mem_map.mp added
      simp [valid cells (List.mem_filter.mp unmatched).1]

end Resolved

/-! The source rows of a query over one table (ADR 0017, S4): a query whose only source
is that table reads its rows in scan order (rowid order, or primary-key order for a
{lit}`WITHOUT ROWID` table), with no fault. -/

/-- For every evaluation context, query whose only source is the table at a position as an inner
join without a condition ({name}`Resolved.QuerySource.first`), and database that has the table at
that position, the source rows are the rows of the table in scan order (rowid order, or primary-key order
for a {lit}`WITHOUT ROWID` table), the width field of the result is the number of columns of the table, and
the fault is none. The lemma does not say that each row has that many cells. Proof sketch:
{name}`Resolved.Query.source_single` gives the rows; the width and the fault come from the definition of the join. -/
theorem Resolved.Query.source_first (context : Resolved.EvalContext) (query : Resolved.Query) (database : Database)
    (position : Nat) (table : Table) (sources : query.sources = [Resolved.QuerySource.first position])
    (present : database.table position = some table) :
    query.source context database =
      some { rows := sourceRows table, width := table.shape.columns.length, fault := .none } := by
  rw [Resolved.QuerySource.first_eq] at sources
  have rows := Resolved.Query.source_single context query database position sources
  simp only [Resolved.Query.source, sources, List.foldlM, Resolved.QuerySource.join, Resolved.QuerySource.joinTable, present,
    Option.map_some, bind, Option.bind, pure, Option.some.injEq] at rows ⊢
  rw [rows, Nat.zero_add]

/-! Join rules of a SELECT (ADR 0027, D1, phase {lit}`source`): the complete rows of each join
kind as a collection, with their order and multiplicity. An inner join gives, for each left row in
order, the left row followed by each matching candidate in candidate order; a left join puts one
row with NULL cells in place of a left row without a match; a right join adds each candidate that
no left row matches after NULL cells, which keep the enclosing query's cells; a full join does both.
The cardinality rule counts the matches of each left row. -/

namespace Resolved

/-- Two-table source rule: for every context, query whose sources are the table at one position
as the first source and then a join of the table at another position, and database with both
tables, the source rows of the query are the rows of the join ({name}`joinRows`) of the scans of
the two tables ({name}`sourceRows`), with the sum of their widths and no fault. Proof sketch: the
fold joins the first table to the one row without cells, which keeps its rows, then the second. -/
theorem Query.source_two_tables (context : EvalContext) (query : Query) (database : Database)
    {firstPosition secondPosition : Nat} {join : QuerySource} {first second : Table}
    (sources : query.sources = [QuerySource.first firstPosition, join]) (isTable : join.source = .table secondPosition)
    (firstPresent : database.table firstPosition = some first) (secondPresent : database.table secondPosition = some second) :
    query.source context database = some
      { rows := joinRows context first.shape.columns.length (sourceRows first) join second.shape.columns.length
          (sourceRows second) [],
        width := first.shape.columns.length + second.shape.columns.length, fault := .none } := by
  simp [Query.source, sources, List.foldlM, QuerySource.join, QuerySource.first_eq, QuerySource.joinTable, joinRows,
    joinRow, joinMatches, QuerySource.matches, bind, Option.bind, pure, firstPresent, secondPresent, isTable]

/-! The plain query value and the rules of a query without {lit}`ORDER BY` and window (ADR 0027,
D1). {lit}`Query.simple` builds the query of a read without aggregation, grouping, ordering,
window, {lit}`HAVING`, {lit}`DISTINCT` or compound. The rules hold for every query with the
named fields: a query without a sort term has one tie group, so the model permits one result,
and a window without {lit}`OFFSET` and {lit}`LIMIT` cuts nowhere. -/

/-- Outer source rule: for every context, database, optional initial database and query that
reads no cell of an outer query, the source rows after the empty outer row
({name}`Query.sourceAfter`) are the source rows of the query ({name}`Query.source`). Proof sketch:
both fold the sources over the one row with no cells. -/
theorem Query.sourceAfter_of_outer_zero (context : EvalContext) (database : Database) (initial : Option Database)
    {query : Query} (outer : query.outer = 0) :
    query.sourceAfter context [] database initial = query.source context database initial := by
  simp [Query.sourceAfter, outerCells, outer, Query.source]

/-! The source rules of a query without a table (ADR 0027, A20): the rows of a pragma, and the rows
of a {lit}`json_each` call, as the only source of the query. A query without {lit}`FROM` has the one
row with no cells ({lit}`Query.source_none`). A {lit}`json_each` call that fails keeps its fault:
the source has the fault {lit}`Fault.may`, and the model describes no result of the statement. A
statement without {lit}`FROM` whose expressions are quiet is quiet ({lit}`Statement.Quiet.selectNoFrom`). -/

/-- Pragma source rule: for every context, database, optional initial database, query, pragma rows
{lit}`pragma` and rows {lit}`rows`, when the only source of the query is {lit}`pragma` as an inner
join without a condition and the model gives the rows {lit}`rows` of {lit}`pragma` over the database
({name}`PragmaRows.rowsOn`), the source rows of the query are {lit}`rows`, with the width field of
the pragma ({name}`PragmaRows.width`) and no fault. The rule does not prove that each row has that
number of cells. For example, the rows of {lit}`PRAGMA table_info(t)` are fixed rows that
resolution computes from the catalog. Proof sketch: the join of an inner source without a condition
keeps the concatenation of the one empty row with each row of the pragma. -/
theorem Query.source_pragma (context : EvalContext) (database : Database) (initial : Option Database) (query : Query)
    (pragma : PragmaRows) (rows : List (List Value))
    (single : query.sources = [{ kind := .inner, source := .pragma pragma, condition := none }])
    (given : pragma.rowsOn database = some rows) :
    query.source context database initial = some { rows, width := pragma.width, fault := .none } := by
  simp [Query.source, single, List.foldlM, QuerySource.join, given, joinRows, joinRow, joinMatches,
    QuerySource.matches, bind, Option.bind, pure]

/-- {lit}`json_each` source rule: for every context, database, optional initial database, query,
JSON expression {lit}`json`, optional path expression {lit}`path` and rows {lit}`rows`, when the only
source of the query is {lit}`json_each(json, path)` as an inner join without a condition and
{name}`Json.eachRows` of the values of the arguments over the empty row gives {lit}`rows`, the source
rows of the query are {lit}`rows`, with the width field {name}`eachWidth` and no fault. Proof
sketch: the one empty row is the only row so far; the join without a condition keeps each JSON row
after it, and no call fails. -/
theorem Query.source_each (context : EvalContext) (database : Database) (initial : Option Database) (query : Query)
    (json : Expr) (path : Option Expr) (rows : List (List Value))
    (single : query.sources = [{ kind := .inner, source := .each json path, condition := none }])
    (parsed : Json.eachRows (json.eval context []) (path.map (·.eval context [])) = .ok rows) :
    query.source context database initial = some { rows, width := eachWidth, fault := .none } := by
  simp [Query.source, single, List.foldlM, QuerySource.join, parsed, joinRow, joinMatches,
    QuerySource.matches, bind, Option.bind, pure, Except.toOption]

/-- {lit}`json_each` fault rule: for every context, database, optional initial database, query,
JSON expression {lit}`json`, optional path expression {lit}`path` and JSON error, when the only
source of the query is {lit}`json_each(json, path)` as an inner join without a condition and
{name}`Json.eachRows` of the values of the arguments over the empty row gives the error, the source
rows of the query are no rows, with the width field {name}`eachWidth` and the fault {name}`Fault.may`. The fault is not removed: the model
describes no result of a statement over these source rows, also not the empty result. Proof
sketch: the call over the one empty row fails, so it gives no row and the fold joins the fault
{name}`Fault.may` to the fault {name}`Fault.none` of the start. -/
theorem Query.source_each_fault (context : EvalContext) (database : Database) (initial : Option Database)
    (query : Query) (json : Expr) (path : Option Expr) (error : Json.JsonError)
    (single : query.sources = [{ kind := .inner, source := .each json path, condition := none }])
    (failed : Json.eachRows (json.eval context []) (path.map (·.eval context [])) = .error error) :
    query.source context database initial = some { rows := [], width := eachWidth, fault := .may } := by
  simp [Query.source, single, List.foldlM, QuerySource.join, failed, joinRow, joinMatches,
    QuerySource.matches, bind, Option.bind, pure, Except.toOption]
  exact Fault.none_join _

/-- An unavailable pragma gives no source. Proof sketch: the only join fails to fetch rows. -/
theorem Query.source_pragma_none (context : EvalContext) (database : Database) (query : Query)
    (pragma : PragmaRows)
    (single : query.sources = [{ kind := .inner, source := .pragma pragma, condition := none }])
    (given : pragma.rowsOn database = none) : query.source context database = none := by
  simp [Query.source, single, List.foldlM, QuerySource.join, given]

/-! The source rule of a derived {lit}`SELECT` (ADR 0027, A17): a query whose only source is a
derived table, a view or a common table expression reads the source as a subquery of the statement
({lit}`Source.subquery`). When the run of that subquery has no fault, ends done and has certain
complete rows, the source rows of the query are the rows of the run, so a proof about the inner
query serves the outer query. When the complete rows are not certain, the query has no source
rows, and the model does not describe the statement. -/

/-- Derived source rule: for every context, database, optional initial database, query whose only
source is an inner join of subquery {lit}`index` of {lit}`width` columns without a condition, when
the run of the subquery for the empty outer row ({name}`EvalContext.subqueries`)

* has the fault {lean}`Fault.none`,
* ends with {lean}`RunEnd.done`, and
* has certain complete rows ({name}`SubqueryRun.sourceCertain`),

then the source rows of the query ({name}`Query.source`) are the rows of the run, with the width
field {lit}`width` and no fault. The rule does not prove that each row has {lit}`width` cells.
Proof sketch: the one join of the empty row with each row of the run
keeps the row, because a join without a condition matches every row. -/
theorem Query.source_derived (context : EvalContext) (database : Database) (initial : Option Database)
    (query : Query) (index width : Nat)
    (single : query.sources = [{ kind := .inner, source := .subquery index width, condition := none }])
    (clean : (context.subqueries index []).fault = .none) (ended : (context.subqueries index []).ending = .done)
    (certain : (context.subqueries index []).sourceCertain = true) :
    query.source context database initial =
      some { rows := (context.subqueries index []).rows, width, fault := .none } := by
  simp [Query.source, single, List.foldlM, QuerySource.join, clean, ended, certain, joinRows, joinRow,
    joinMatches, QuerySource.matches, bind, Option.bind, pure]

/-- Uncertain derived source rule: for every context, database, optional initial database, query
whose sources start with a join of subquery {lit}`index` of {lit}`width` columns, when the run of
the subquery for the empty outer row does not have certain complete rows
({name}`SubqueryRun.sourceCertain`), the query has no source rows ({name}`Query.source`). So no
proof about the outer query follows from a window of the inner query that can choose different
rows. -/
theorem Query.source_derived_uncertain (context : EvalContext) (database : Database) (initial : Option Database)
    (query : Query) (kind : JoinKind) (index width : Nat) (condition : Option Expr) (rest : List QuerySource)
    (sources : query.sources = { kind, source := .subquery index width, condition } :: rest)
    (uncertain : (context.subqueries index []).sourceCertain = false) :
    query.source context database initial = none := by
  simp [Query.source, sources, QuerySource.join, uncertain, bind, Option.bind]

end Resolved

/-! Faults of a query source and its joins. -/

/-- For each context, database, initial database, source and source rows {lit}`state` whose fault
is not {lean}`Resolved.Fault.must`: the source rows after the join of the source
({name}`Resolved.QuerySource.join`), if any, have a fault that is not {lean}`Resolved.Fault.must`.
Proof sketch: only a {lit}`json_each` source changes the fault, to the join with
{lean}`Resolved.Fault.may`. -/
theorem Resolved.QuerySource.join_fault_ne_must {context : Resolved.EvalContext}
    {database : Database} {initial : Option Database} {state result : Resolved.SourceRows}
    {join : Resolved.QuerySource} (clean : state.fault ≠ .must)
    (joined : join.join context database initial state = some result) : result.fault ≠ .must := by
  unfold Resolved.QuerySource.join at joined
  split at joined
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp joined
    exact clean
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp joined
    exact clean
  · cases joined
    dsimp only
    split
    · exact Resolved.Fault.join_may_ne_must clean
    · exact clean
  · dsimp only at joined
    split at joined
    · cases joined
    · cases joined
      exact clean
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp joined
    exact clean

/-- For each context, query, database and initial database: the source rows that
{name}`Resolved.Query.source` gives have a fault that is not {lean}`Resolved.Fault.must`.
Proof sketch: induction on the sources from the start, whose fault is
{lean}`Resolved.Fault.none`, with {name}`Resolved.QuerySource.join_fault_ne_must`. -/
theorem Resolved.Query.source_fault_ne_must {context : Resolved.EvalContext} {query :
  Resolved.Query}
    {database : Database} {initial : Option Database} {source : Resolved.SourceRows}
    (found : query.source context database initial = some source) : source.fault ≠ .must := by
  unfold Resolved.Query.source at found
  suffices folds : ∀ (sources : List Resolved.QuerySource) (state : Resolved.SourceRows),
      state.fault ≠ .must →
      sources.foldlM (Resolved.QuerySource.join context database initial) state = some source →
      source.fault ≠ .must from folds _ _ (by decide) found
  intro sources
  induction sources with
  | nil =>
    intro state clean done
    cases done
    exact clean
  | cons join rest ih =>
    intro state clean done
    simp only [List.foldlM_cons, bind, Option.bind] at done
    cases joined : join.join context database initial state with
    | none => rw [joined] at done; cases done
    | some next =>
      rw [joined] at done
      exact ih next (Resolved.QuerySource.join_fault_ne_must clean joined) done

end Belay.Sqlite.Model
