module

public import Belay.Sqlite.Model.Expressions.RowwiseLaws
public import Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
public import Belay.Sqlite.Model.Query.Calm.PragmaRun
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Eval.ExceptExecutionLaws
public import Belay.Sqlite.Model.Query.Eval.NestedDispatch
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.TwoStateLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Query.Eval.SourceLaws
import Belay.Sqlite.Model.Resolution.Ddl.PragmaLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import Belay.Sqlite.Model.Resolution.Write.BackfillLaws
import all Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import all Belay.Sqlite.Model.Query.Eval.ExceptExecutionLaws
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedDispatch
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.TwoStateLaws

public section

set_option doc.verso true

/-! Clock independence of a two-state difference. -/

namespace Belay.Sqlite.Model

/-- For every statement {name}`Resolved.notExistsExcept` whose compound has the shape of
{name}`Resolved.Query.PlainExcept` and whose condition and columns are row-wise ({name}`Resolved.Expr.Rowwise`), the
statement is calm. Proof sketch: the
expressions of the statement are those of the main query ({lit}`NOT EXISTS` and the literal one), the compound (none)
and the two terms, which are row-wise and so calm. -/
theorem Resolved.notExistsExcept_calm (compound : Resolved.Query) (position : Nat) (condition : Resolved.Expr)
    (columns : List Resolved.Expr) (names : List String) (collations : List Collation)
    (shape : compound.PlainExcept 1 2 collations) (conditionOk : condition.Rowwise)
    (columnsOk : ∀ c ∈ columns, c.Rowwise) :
    (Resolved.notExistsExcept compound position condition columns names).Calm := by
  have rowwise1 := Resolved.Query.simple_expressions_rowwise
    [{ kind := .inner, source := .initialTable position, condition := none }] (some condition) columns names
    (by simp [Resolved.QuerySource.initial_expressions]) (by simpa using conditionOk) columnsOk
  have rowwise2 := Resolved.Query.simple_expressions_rowwise [Resolved.QuerySource.first position] none columns names
    (by simp [Resolved.QuerySource.first_expressions]) (by simp) columnsOk
  intro expression member
  simp only [Resolved.Statement.clockExpressions_query, Resolved.notExistsExceptSubqueries,
    Resolved.Query.selectOneWhere_expressions, shape.expressions, List.mem_append, List.mem_cons,
    List.mem_nil_iff, or_false, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append] at member
  rcases member with (rfl | rfl) | member | member
  · exact (Resolved.Expr.calm_not _).mpr (Resolved.Expr.calm_exists _)
  · exact Resolved.Expr.calm_literal _
  · exact (rowwise1 expression member).calm
  · exact (rowwise2 expression member).calm

/-- The two rowwise terms of a plain EXCEPT need only an existence check.
Proof sketch: neither leaf contains a reader, the compound has no window, and
the outer filter asks only whether the compound returns a row. -/
theorem Resolved.notExistsExcept_scans (compound : Resolved.Query) (position : Nat) (condition : Resolved.Expr)
    (columns : List Resolved.Expr) (names : List String) (collations : List Collation)
    (shape : compound.PlainExcept 1 2 collations) (conditionOk : condition.Rowwise)
    (columnsOk : ∀ c ∈ columns, c.Rowwise) :
    let q := Resolved.Query.selectOneWhere (.not (.exists 0))
    let subs := Resolved.notExistsExceptSubqueries compound position condition columns names
    q.plainScans subs = true ∧ q.usesBlock subs = true := by
  intro q subs
  have calm := Resolved.notExistsExcept_calm compound position condition columns names collations shape conditionOk columnsOk
  have plain : Resolved.subqueriesPlain (q.nestedSubqueries subs) = true := calm.subqueries_plain
  have localRead {e : Resolved.Expr} (h : e.Rowwise) : e.any Resolved.Expr.namesSubquery =
    false := by
    induction h <;> rw [Resolved.Expr.any_step] <;> simp_all [Resolved.Expr.namesSubquery_step]
  have clean {t : Resolved.Query} (rowwise : ∀ e ∈ t.expressions, e.Rowwise) :
      t.withoutExpressionSubqueries = true := by
    simp only [Resolved.Query.withoutExpressionSubqueries, Bool.not_eq_true', List.any_eq_false]
    exact fun e he => by simp [localRead (rowwise e he)]
  have left := Resolved.Query.simple_expressions_rowwise
    [{kind := .inner, source := .initialTable position, condition := none}] (some condition)
    columns names (by simp [Resolved.QuerySource.initial_expressions]) (by simpa using conditionOk)
      columnsOk
  have right := Resolved.Query.simple_expressions_rowwise [Resolved.QuerySource.first position]
    none columns names (by simp [Resolved.QuerySource.first_expressions])
    (by simp) columnsOk
  have stable : q.plainScans subs = true := by
    unfold Resolved.Query.plainScans
    rw [plain]
    have main : q.plainScan = true := by simp [q, Resolved.Query.simple_eq, Resolved.Query.plainScan]
    suffices q.existenceInputs subs = true by simp [main, this]
    have pureLeft := clean left
    have pureRight := clean right
    have ce : compound.withoutExpressionSubqueries = true := by
      simp [Resolved.Query.withoutExpressionSubqueries, shape.expressions]
    have scanLeft : (Resolved.initialTerm position condition columns names).plainScan = true := by
      simp [Resolved.Query.plainScan, Resolved.initialTerm, Resolved.Query.simple_eq]
    have scanRight : (Resolved.currentTerm position columns names).plainScan = true := by
      simp [Resolved.Query.plainScan, Resolved.currentTerm, Resolved.Query.simple_eq, Resolved.QuerySource.first_eq]
    unfold Resolved.Query.existenceInputs
    rw [show q.anyReader (fun _ r => r != .existence) = false by
      simp only [q, Resolved.Query.anyReader, Resolved.Query.selectOneWhere_expressions]
      simp [Resolved.Query.decidingOperands, Resolved.Query.selectOneWhere, Resolved.Query.simple_eq,
        Resolved.Expr.any_step _ (.not (.exists 0)), Resolved.Expr.any_step _ (.exists 0),
        Resolved.Expr.any_step _ (.literal (.integer 1)), Resolved.Expr.reader?]
      rfl]
    simp only [subs, Resolved.notExistsExceptSubqueries, List.all_cons, List.all_nil,
      pureLeft, pureRight, ce, shape.compound, shape.orderBy, shape.limit, shape.limitParameter,
      shape.offset, shape.offsetParameter, Resolved.Query.childIndices]
    simp [Resolved.initialTerm, Resolved.currentTerm, Resolved.Query.simple_eq,
      Resolved.QuerySource.first_eq] at pureLeft pureRight scanLeft scanRight ⊢
    simp [scanLeft, scanRight]
  refine ⟨stable, ?_⟩
  have empty : q.childIndices = [] := by
    simp [q, Resolved.Query.simple_eq, Resolved.Query.childIndices]
  simp [Resolved.Query.usesBlock, plain, empty]
  simp [q, Resolved.Query.simple_eq]

/-- The foreign-key pragma reads only columns, so no expression fails or reads external state. -/
theorem keyCheckQuery_calm (table : Option Nat) : (keyCheckQuery table).Calm := by
  intro expression member
  simp only [keyCheckQuery_expressions, List.mem_cons, List.not_mem_nil, or_false] at member
  have column (i : Nat) : (Resolved.Expr.column i).Calm := by
    have step (test : Resolved.Expr → Bool) := Resolved.Expr.any_step test (.column i)
    refine ⟨?_, ?_, fun kind => ?_⟩
    · rw [step]
      exact Resolved.Expr.isFallibleCall_step (.column i)
    · rw [step]
      exact Resolved.Expr.readsClockHere_step (.column i)
    · rw [step]
      exact Resolved.Expr.readsCounterHere_step kind (.column i)
  rcases member with rfl | rfl | rfl | rfl <;> exact column _

/-- For any context, database and table choice, the single pragma source
returns the supplied rows without a fault. Apply {name}`Resolved.Query.source_pragma`
and use the four-column width of the foreign key check. -/
theorem keyCheckQuery_source (context : Resolved.EvalContext) (database : Database)
    (table : Option Nat) (rows : List (List Value))
    (found : (Resolved.PragmaRows.foreignKeyCheck table).rowsOn database = some rows) :
    (pragmaQuery (.foreignKeyCheck table) foreignKeyCheckNames).source context database =
      some { rows, width := 4, fault := .none } := by
  rw [Resolved.Query.source_pragma context database _ _ _ _ (pragmaQuery_sources _ _) found,
    Resolved.PragmaRows.width_foreignKeyCheck]

end Belay.Sqlite.Model
