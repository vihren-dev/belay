module

public import Belay.Sqlite.Model.Expressions.ContextLaws
public import Belay.Sqlite.Model.Expressions.RowwiseLaws
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.ExceptExecutionLaws
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.ExceptCombineLaws
import all Belay.Sqlite.Model.Query.Eval.ExceptExecutionLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.ScanLaws
import all Belay.Sqlite.Model.Query.Eval.SelectRulesLaws
import all Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.SourceLaws
import all Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws

public section

set_option doc.verso true

/-! Comparing two database states with NOT EXISTS and EXCEPT. -/

namespace Belay.Sqlite.Model

/-- The first term of the compound: the columns and the condition over the table at a position of the initial
database, in written order. -/
abbrev Resolved.initialTerm (position : Nat) (condition : Resolved.Expr) (columns : List Resolved.Expr)
    (names : List String) : Resolved.Query :=
  Resolved.Query.simple [{ kind := .inner, source := .initialTable position, condition := none }] (some condition)
    (columns.map Resolved.Output.scalar) names

/-- The second term of the compound: the columns of the table at a position of the current database, without
a condition. -/
abbrev Resolved.currentTerm (position : Nat) (columns : List Resolved.Expr) (names : List String) : Resolved.Query :=
  Resolved.Query.simple [Resolved.QuerySource.first position] none (columns.map Resolved.Output.scalar) names

/-- The subqueries of {lit}`SELECT 1 WHERE NOT EXISTS (q)`: the compound {lit}`q` (subquery 0) and its two terms
(subqueries 1 and 2). -/
abbrev Resolved.notExistsExceptSubqueries (compound : Resolved.Query) (position : Nat) (condition : Resolved.Expr)
    (columns : List Resolved.Expr) (names : List String) : List Resolved.Query :=
  [compound, Resolved.initialTerm position condition columns names, Resolved.currentTerm position columns names]

/-- The statement {lit}`SELECT 1 WHERE NOT EXISTS (q)` with the compound {lit}`q`, whose terms are the subqueries 1
and 2 of the statement. -/
abbrev Resolved.notExistsExcept (compound : Resolved.Query) (position : Nat) (condition : Resolved.Expr)
    (columns : List Resolved.Expr) (names : List String) : Resolved.Statement :=
  .query (Resolved.Query.selectOneWhere (.not (.exists 0)))
    (Resolved.notExistsExceptSubqueries compound position condition columns names)

/-- For every row-wise sources, condition and columns, every expression of the simple query is
row-wise. Proof sketch: the expressions of a simple query are its condition, those of its sources and its columns. -/
theorem Resolved.Query.simple_expressions_rowwise (sources : List Resolved.QuerySource)
    (filter : Option Resolved.Expr) (columns : List Resolved.Expr) (names : List String)
    (sourcesOk : ∀ join ∈ sources, ∀ e ∈ join.expressions, e.Rowwise) (filterOk : ∀ e ∈ filter.toList, e.Rowwise)
    (columnsOk : ∀ c ∈ columns, c.Rowwise) :
    ∀ e ∈ (Resolved.Query.simple sources filter (columns.map Resolved.Output.scalar) names).expressions, e.Rowwise := by
  intro e he
  rw [Resolved.Query.simple_scalar_expressions] at he
  simp only [List.mem_append, List.mem_flatMap] at he
  rcases he with (he | ⟨join, member, he⟩) | he
  · exact filterOk e he
  · exact sourcesOk join member e he
  · exact columnsOk e he

/-- For every simple query whose condition and columns are row-wise, every rows and two contexts with the same bound
values, the one result is the same in both contexts. In plain words: a term of a compound gives the same rows in the
context of the statement as in the plain context of the values. Proof sketch: the rows are the columns of the rows that
{lit}`WHERE` keeps ({name}`Resolved.Query.results_plain_unordered`), and a row-wise expression evaluates in the same way in
both contexts ({name}`Resolved.Expr.Rowwise.evaluate_congr`). -/
theorem Resolved.Query.simple_results_congr (sources : List Resolved.QuerySource) (filter : Option Resolved.Expr)
    (columns : List Resolved.Expr) (names : List String) (filterOk : ∀ e ∈ filter.toList, e.Rowwise)
    (columnsOk : ∀ c ∈ columns, c.Rowwise) (first second : Resolved.EvalContext)
    (same : first.parameters = second.parameters) (rows : List (List Value)) :
    (Resolved.Query.simple sources filter (columns.map Resolved.Output.scalar) names).results first rows =
      (Resolved.Query.simple sources filter (columns.map Resolved.Output.scalar) names).results second rows := by
  have each : ∀ e : Resolved.Expr, e.Rowwise → ∀ row, e.eval first row = e.eval second row := fun e rowwise row => by
    exact rowwise.eval_congr first second row same
  rw [Resolved.Query.simple_eq]
  rw [Resolved.Query.results_plain_unordered first rfl rfl rfl rfl rfl rfl,
    Resolved.Query.results_plain_unordered second rfl rfl rfl rfl rfl rfl]
  have kept : Resolved.filtered first (Resolved.Query.simple sources filter (columns.map Resolved.Output.scalar) names) rows =
      Resolved.filtered second (Resolved.Query.simple sources filter (columns.map Resolved.Output.scalar) names) rows := by
    rw [Resolved.Query.simple_eq]
    unfold Resolved.filtered
    refine List.filter_congr fun row _ => ?_
    cases filter with
    | none => rfl
    | some condition =>
      simp [each condition (filterOk condition (by simp)) row]
  rw [Resolved.Query.simple_eq] at kept
  rw [kept]
  refine List.map_congr_left fun row _ => ?_
  dsimp only [Resolved.Query.rowOutput]
  simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left fun column member => by simp [each column (columnsOk column member) row]

/-! The output of {lit}`SELECT 1 WHERE NOT EXISTS (SELECT … FROM before.t WHERE p EXCEPT SELECT … FROM t)` (ADR 0017,
S6), observed with the initial database. The statement has no source and three subqueries: the compound
(subquery 0), the term over the table of the initial database with the condition {lit}`p` (subquery 1), and the term
over the table of the current database (subquery 2). The output has rows when every row of the first term equals a
row of the second, and the rows of the first term are identical where they compare equal. -/

/-- For every counters, values, databases, positions, tables and terms as in the statement
{name}`Resolved.notExistsExcept`, with every row of the first term a row of the second, and the rows of the first term
identical where they compare equal, subquery 0 of the context of the statement for the empty outer row has no row and no
fault. In plain words: the compound {lit}`q1 EXCEPT q2` is empty and quiet. Proof sketch: subquery 1 reads the initial
table and subquery 2 the current table ({name}`Resolved.Query.subqueryRun_of_faultless`); their results in the context of
the subqueries are the results in the context of the values ({name}`Resolved.Query.simple_results_congr`);
{name}`Resolved.Query.PlainExcept.subqueryRun` gives the rows of the compound, which
{name}`CompoundOperator.except_combine_eq_nil` shows empty. -/
theorem Resolved.notExistsExcept_context_zero (counters : Counters) (parameters : List Value) (database initial : Database)
    (compound : Resolved.Query) (position : Nat) (condition : Resolved.Expr) (columns : List Resolved.Expr)
    (names : List String) (collations : List Collation) (initialTable currentTable : Table)
    (shape : compound.PlainExcept 1 2 collations) (conditionOk : condition.Rowwise)
    (columnsOk : ∀ c ∈ columns, c.Rowwise) (presentInitial : initial.table position = some initialTable)
    (presentCurrent : database.table position = some currentTable)
    (subset : ∀ row ∈ (Resolved.initialTerm position condition columns names).results
        (Resolved.EvalContext.bound parameters) (sourceRows initialTable),
      row ∈ (Resolved.currentTerm position columns names).results (Resolved.EvalContext.bound parameters)
        (sourceRows currentTable))
    (identical : equalRowsIdentical collations ((Resolved.initialTerm position condition columns names).results
      (Resolved.EvalContext.bound parameters) (sourceRows initialTable)) = true) :
    ((Resolved.statementContext 0 counters parameters database
      (Resolved.notExistsExceptSubqueries compound position condition columns names) (some initial)).subqueries 0 []).rows = [] ∧
    ((Resolved.statementContext 0 counters parameters database
      (Resolved.notExistsExceptSubqueries compound position condition columns names) (some initial)).subqueries 0 []).fault = .none := by
  have rowwise1 := Resolved.Query.simple_expressions_rowwise [{ kind := .inner, source := .initialTable position, condition := none }]
    (some condition) columns names (by simp [Resolved.QuerySource.initial_expressions]) (by simpa using conditionOk) columnsOk
  have rowwise2 := Resolved.Query.simple_expressions_rowwise [Resolved.QuerySource.first position]
    none columns names (by simp [Resolved.QuerySource.first_expressions]) (by simp) columnsOk
  let ctx1 := subqueryContext 0 counters parameters database
    (Resolved.notExistsExceptSubqueries compound position condition columns names) (some initial) 1
  let ctx2 := subqueryContext 0 counters parameters database
    (Resolved.notExistsExceptSubqueries compound position condition columns names) (some initial) 2
  have leftRun : ctx2.subqueries 1 [] = (Resolved.initialTerm position condition columns names).subqueryRun ctx1 database []
    (some initial) := rfl
  have rightRun : ctx2.subqueries 2 [] = (Resolved.currentTerm position columns names).subqueryRun ctx1 database []
    (some initial) := rfl
  have plain : ∀ query : Resolved.Query, (∀ e ∈ query.expressions, e.Rowwise) →
      query.expressions.all (!·.any Resolved.Expr.isFallibleCall) = true := fun query rowwise => by
    simp only [List.all_eq_true, Bool.not_eq_true']
    exact fun e member => (rowwise e member).calm.1
  have fields : ∀ {query : Resolved.Query} {source : Resolved.SourceRows}, query.compound = none →
      query.limitParameter = none → query.offsetParameter = none → query.outer = 0 →
      query.source ctx1 database (some initial) = some source → source.fault = .none →
      query.expressions.all (!·.any Resolved.Expr.isFallibleCall) = true →
      (∀ row ∈ [] :: source.rows, ∀ e ∈ query.expressions, (e.evaluate ctx1 row).2 = .none) →
      query.fails ctx1 source.rows = false → query.distinctRowsCertain ctx1 source.rows = true →
      (query.subqueryRun ctx1 database [] (some initial)).rows = query.results ctx1 source.rows ∧
        (query.subqueryRun ctx1 database [] (some initial)).fault = .none ∧
        (query.subqueryRun ctx1 database [] (some initial)).ending = .done := by
    intro query source single limitParameter offsetParameter outer found clean plainQuery faultless noOverflow distinct
    rw [Resolved.Query.subqueryRun_of_faultless ctx1 database [] (some initial) single limitParameter offsetParameter
      (by rw [Resolved.Query.sourceAfter_of_outer_zero _ _ _ outer]; exact found) clean plainQuery faultless noOverflow
      distinct]
    exact ⟨rfl, rfl, rfl⟩
  have simpleFields (sources : List Resolved.QuerySource) (filter : Option Resolved.Expr)
      (outputs : List Resolved.Output) (labels : List String) :
      let query := Resolved.Query.simple sources filter outputs labels
      query.compound = none ∧ query.limitParameter = none ∧ query.offsetParameter = none ∧
        query.outer = 0 ∧ query.sources = sources ∧ ∀ rows, query.fails ctx1 rows = false ∧
          query.distinctRowsCertain ctx1 rows = true := by
    simp only [Resolved.Query.simple_eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨single, limitParam, offsetParam, outer, sources, result⟩ := simpleFields
    [{ kind := .inner, source := .initialTable position, condition := none }] (some condition)
    (columns.map Resolved.Output.scalar) names
  have leftFields := fields (query := Resolved.initialTerm position condition columns names)
    single limitParam offsetParam outer
    (Resolved.Query.source_initialTable ctx1 _ database initial position initialTable sources presentInitial) rfl
    (plain _ rowwise1) (fun row _ e member => (rowwise1 e member).fault_none ctx1 row) (result _).1 (result _).2
  obtain ⟨single, limitParam, offsetParam, outer, sources, result⟩ := simpleFields
    [Resolved.QuerySource.first position] none (columns.map Resolved.Output.scalar) names
  have rightFields := fields (query := Resolved.currentTerm position columns names)
    single limitParam offsetParam outer
    (Resolved.Query.source_first_from ctx1 _ database (some initial) position currentTable sources presentCurrent) rfl
    (plain _ rowwise2) (fun row _ e member => (rowwise2 e member).fault_none ctx1 row) (result _).1 (result _).2
  rw [← leftRun] at leftFields
  rw [← rightRun] at rightFields
  have sameParameters : ctx1.parameters = (Resolved.EvalContext.bound parameters).parameters := rfl
  rw [Resolved.Query.simple_results_congr _ _ _ _ (by simpa using conditionOk) columnsOk ctx1 _ sameParameters] at leftFields
  rw [Resolved.Query.simple_results_congr _ _ _ _ (by simp) columnsOk ctx1 _ sameParameters] at rightFields
  have final := shape.subqueryRun ctx2 database (some initial) leftFields.2.2 rightFields.2.2
    (by rw [leftFields.1]; exact identical)
  have zeroRun : (Resolved.statementContext 0 counters parameters database
      (Resolved.notExistsExceptSubqueries compound position condition columns names) (some initial)).subqueries 0 [] =
      compound.subqueryRun ctx2 database [] (some initial) := rfl
  rw [zeroRun]
  refine ⟨?_, final.2⟩
  rw [final.1, leftFields.1, rightFields.1]
  exact CompoundOperator.except_combine_eq_nil collations _ _ subset

/-! Membership and inclusion of initial and current rows. -/

/-- For every context, rows, condition and columns, a row is a result of the first term exactly when the output of a
source row that the condition keeps. In plain words: the term outputs the columns of the rows with a true condition.
Proof sketch: the rows of a simple query are the output rows of the rows that {lit}`WHERE` keeps
({name}`Resolved.Query.results_plain_unordered`). -/
theorem Resolved.initialTerm_mem_results (position : Nat) (condition : Resolved.Expr) (columns : List Resolved.Expr)
    (names : List String) (context : Resolved.EvalContext) (rows : List (List Value)) (output : List Value) :
    output ∈ (Resolved.initialTerm position condition columns names).results context rows ↔
      ∃ row ∈ rows, Resolved.truthy (condition.eval context row) = true ∧ output = columns.map (·.eval context row) := by
  unfold Resolved.initialTerm
  rw [Resolved.Query.simple_eq, Resolved.Query.results_plain_unordered _ rfl rfl rfl rfl rfl rfl]
  simp only [List.mem_map, Resolved.mem_filtered, Resolved.Query.rowOutput, Option.all_some]
  constructor
  · rintro ⟨row, ⟨member, kept⟩, rfl⟩
    exact ⟨row, member, kept, by simp [Function.comp_def]⟩
  · rintro ⟨row, member, kept, rfl⟩
    exact ⟨row, ⟨member, kept⟩, by simp [Function.comp_def]⟩

/-- For every context, rows and columns, a row is a result of the second term exactly when it is the output of a source
row. In plain words: the term outputs the columns of every row. Proof sketch: as
{name}`Resolved.initialTerm_mem_results`, without a condition. -/
theorem Resolved.currentTerm_mem_results (position : Nat) (columns : List Resolved.Expr) (names : List String)
    (context : Resolved.EvalContext) (rows : List (List Value)) (output : List Value) :
    output ∈ (Resolved.currentTerm position columns names).results context rows ↔
      ∃ row ∈ rows, output = columns.map (·.eval context row) := by
  unfold Resolved.currentTerm
  rw [Resolved.Query.simple_eq, Resolved.Query.results_plain_unordered _ rfl rfl rfl rfl rfl rfl]
  simp only [List.mem_map, Resolved.mem_filtered, Resolved.Query.rowOutput, Option.all_none,
    and_true]
  constructor
  · rintro ⟨row, member, rfl⟩
    exact ⟨row, member, by simp [Function.comp_def]⟩
  · rintro ⟨row, member, rfl⟩
    exact ⟨row, member, by simp [Function.comp_def]⟩

/-- For any two input row lists, if every row kept by the condition in the first list
occurs in the second, each output of {name}`Resolved.initialTerm` occurs in the results
of {name}`Resolved.currentTerm` with the same columns and evaluation context.
Proof sketch: use the same input row as the witness for both projections. -/
theorem Resolved.project_selected_subset {before after : List (List Value)} {pos : Nat}
    {condition : Resolved.Expr} {columns : List Resolved.Expr} {names : List String} {ctx : Resolved.EvalContext}
    (survive : before.filter (conditionKeeps (some condition) ctx) ⊆ after) :
    (initialTerm pos condition columns names).results ctx before ⊆
      (currentTerm pos columns names).results ctx after := by
  intro output member
  obtain ⟨cells, scanned, kept, rfl⟩ := (initialTerm_mem_results ..).mp member
  exact (currentTerm_mem_results ..).mpr ⟨cells, survive (List.mem_filter.mpr ⟨scanned, kept⟩), rfl⟩

/-- For every table with distinct rowids whose rowid alias is the first column, every context, condition, and columns
and collations that both start with the first column: no two results of the first term over the table compare equal
unless they are the same list. In plain words: equal keys mean the same row. Proof sketch: the first cell of a row
is its rowid ({name}`Row.Aliased`), so two results that compare equal in the first cell come from rows with
the same rowid, which are one row ({name}`Table.RowidsDistinct.row_eq`). -/
theorem Resolved.notExistsExcept_identical (position : Nat) (condition : Resolved.Expr) (first : Resolved.Expr)
    (columns : List Resolved.Expr) (names : List String) (collation : Collation) (collations : List Collation)
    (table : Table) (context : Resolved.EvalContext) (distinct : table.RowidsDistinct) (aliased : table.RowsAliased)
    (alias : table.shape.rowidAlias = some 0) (firstColumn : first = .column 0) :
    Resolved.equalRowsIdentical (collation :: collations)
      ((Resolved.initialTerm position condition (first :: columns) names).results context (Resolved.sourceRows table)) =
      true := by
  unfold Resolved.equalRowsIdentical
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  intro left leftMember right rightMember
  by_cases same : Resolved.sameOutput (collation :: collations) left right = true
  · right
    obtain ⟨leftCells, leftScanned, -, rfl⟩ := (Resolved.initialTerm_mem_results _ _ _ _ _ _ _).1 leftMember
    obtain ⟨rightCells, rightScanned, -, rfl⟩ := (Resolved.initialTerm_mem_results _ _ _ _ _ _ _).1 rightMember
    obtain ⟨leftRow, leftIn, rfl⟩ := (mem_sourceRows_iff table leftCells).1 leftScanned
    obtain ⟨rightRow, rightIn, rfl⟩ := (mem_sourceRows_iff table rightCells).1 rightScanned
    simp only [Table.RowsAliased_iff_forall, Row.Aliased_iff] at aliased
    have leftKey := aliased leftRow leftIn 0 alias
    have rightKey := aliased rightRow rightIn 0 alias
    have compared : collation.compare (leftRow.values.getD 0 .null) (rightRow.values.getD 0 .null) = .eq := by
      unfold Resolved.sameOutput at same
      simp only [Bool.and_eq_true, List.all_eq_true] at same
      have head := same.2 (collation, leftRow.values.getD 0 .null, rightRow.values.getD 0 .null) (by
        simp [firstColumn, Resolved.Expr.eval_column])
      simpa using head
    simp only [List.getD_eq_getElem?_getD, leftKey, rightKey, Option.getD_some,
      Collation.compare_integer, Int.compare_eq_eq] at compared
    have sameRow : leftRow = rightRow := distinct.row_eq leftIn rightIn compared
    rw [sameRow]
  · left
    simpa using same

end Belay.Sqlite.Model
