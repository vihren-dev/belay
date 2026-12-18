module

public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
public import Belay.Sqlite.Model.Resolution.Select.QueryExpressions
public import Belay.Sqlite.Model.Resolution.Write.StatementCounterReads
public import Belay.Sqlite.Model.Resolution.Write.StatementExpressions
import Belay.Sqlite.Model.Resolution.Scope.StatementControlLaws
import all Belay.Sqlite.Model.Resolution.Write.StatementCounterReads
import all Belay.Sqlite.Model.Resolution.Write.StatementExpressions

public section

set_option doc.verso true

/-! The expressions read by query statements. -/

namespace Belay.Sqlite.Model.Resolved

/-- A query statement lists the expressions of the outer query first, followed by
those of each subquery in order. With no subqueries only the outer list remains.
Proof sketch: unfold the query case of {name}`Statement.clockExpressions`. -/
theorem Statement.clockExpressions_query (query : Query) (subqueries : List Query) :
    (Statement.query query subqueries).clockExpressions =
      query.expressions ++ subqueries.flatMap Query.expressions := by
  rfl

/-- A stored value has no expression to evaluate. Proof sketch: use the value case. -/
theorem Cell.expression?_value (value : Value) : (Cell.value value).expression? = none := by rfl

/-- A statement reads no counters if no expression observes any counter.
Proof sketch: the filter rejects every candidate kind. -/
theorem Statement.counterReads_nil {statement : Statement}
    (free : ∀ expression ∈ statement.clockExpressions, ∀ kind,
      expression.any (Expr.readsCounterHere kind) = false) : statement.counterReads = [] := by
  unfold Statement.counterReads
  simp only [List.filter_eq_nil_iff, List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
  intro kind _ expression member
  simp [free expression member kind]

/-- Neither form of a schema definition evaluates an expression that reads counters.
Proof sketch: both expression lists are empty. -/
theorem Statement.counterReads_definition {statement : Statement} (definition : statement.kind = .definition) :
    statement.counterReads = [] := by
  apply Statement.counterReads_nil
  rcases Statement.definition_cases definition with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    simp [Statement.clockExpressions]

end Belay.Sqlite.Model.Resolved
