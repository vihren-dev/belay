module

import Belay.Sqlite.Model.Resolution.Select.QueryExpressionsLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.ExceptCombineLaws
import all Belay.Sqlite.Model.Query.Eval.ExceptSubqueryRunLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.SelectProjectionRulesLaws
import all Belay.Sqlite.Model.Query.Eval.SelectSubqueryRulesLaws
public import Belay.Sqlite.Model.Expressions.RowwiseExprLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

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

end Belay.Sqlite.Model
