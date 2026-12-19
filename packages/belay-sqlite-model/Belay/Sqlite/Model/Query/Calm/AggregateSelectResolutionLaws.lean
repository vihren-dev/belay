module

import Belay.Sqlite.Model.Resolution.Select.QueryExpressionsLaws
import Belay.Sqlite.Model.Resolution.Write.StatementExpressionsLaws
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import all Belay.Sqlite.Model.Query.Eval.CountOfLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws

public section

set_option doc.verso true

/-! Conditions for a calm aggregate read from a single table. -/

namespace Belay.Sqlite.Model

/-- For every condition and aggregate whose expressions are calm ({name}`Resolved.Expr.Calm`) and every position, the
statement of the whole-table aggregate query of the first source of a table is calm
({name}`Resolved.Statement.Calm`): the first source of a table has no expression, so the expressions of the
statement are the condition and the operands of the aggregate. Proof sketch: list the expressions of the query. -/
theorem Resolved.Statement.Calm.aggregateOf_first (position : Nat) (condition : Option Resolved.Expr)
    (aggregate : Resolved.Aggregate) (name : String) (conditionCalm : ∀ expression ∈ condition.toList, expression.Calm)
    (operandsCalm : ∀ expression ∈ (Resolved.Output.aggregate aggregate).operands, expression.Calm) :
    (Resolved.Statement.query
      (Resolved.Query.aggregateOf [Resolved.QuerySource.first position] condition aggregate name) []).Calm := by
  unfold Resolved.Statement.Calm
  simp only [Resolved.Statement.clockExpressions_query, Resolved.Query.aggregateOf_expressions,
    Resolved.QuerySource.first_expressions, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append]
  intro expression member
  exact member.elim (conditionCalm expression) (operandsCalm expression)

end Belay.Sqlite.Model
