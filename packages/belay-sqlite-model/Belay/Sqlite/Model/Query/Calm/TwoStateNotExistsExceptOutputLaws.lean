module

import Belay.Sqlite.Model.Query.Calm.ExprCalmLaws
import Belay.Sqlite.Model.Resolution.Select.QueryExpressionsLaws
import Belay.Sqlite.Model.Resolution.Write.StatementExpressionsLaws
import all Belay.Sqlite.Model.Query.Calm.RowwiseCalmLaws
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import all Belay.Sqlite.Model.Query.Eval.ExceptSubqueryRunLaws
import all Belay.Sqlite.Model.Query.Eval.TwoStateNotExistsExceptLaws
public import Belay.Sqlite.Model.Expressions.RowwiseExprLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Eval.ExceptSubqueryRunLaws
public import Belay.Sqlite.Model.Query.Eval.TwoStateNotExistsExceptLaws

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

end Belay.Sqlite.Model
