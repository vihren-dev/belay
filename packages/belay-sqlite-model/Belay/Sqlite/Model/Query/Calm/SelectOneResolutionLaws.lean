module

import Belay.Sqlite.Model.Query.Calm.ExprCalmLaws
import Belay.Sqlite.Model.Resolution.Select.QueryExpressionsLaws
import Belay.Sqlite.Model.Resolution.Write.StatementExpressionsLaws
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import all Belay.Sqlite.Model.Query.Calm.StatementQuietLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Calm.StatementQuietLaws

public section

set_option doc.verso true

/-! Calm and quiet reads of a single table. -/

namespace Belay.Sqlite.Model

/-- For every condition whose expressions are calm ({name}`Resolved.Expr.Calm`) and every position, the
statement of the query {lit}`SELECT 1 FROM t WHERE p` that resolution gives is calm
({name}`Resolved.Statement.Calm`): the literal one is calm, and the first source of a table has no
expression. Proof sketch: the expressions of the statement are the condition and the literal. -/
theorem Resolved.Statement.Calm.selectOne (position : Nat) (condition : Option Resolved.Expr)
    (calm : ∀ expression ∈ condition.toList, expression.Calm) :
    (Resolved.Statement.query (Resolved.Query.simple [Resolved.QuerySource.first position] condition
      [.scalar (.literal (.integer 1))] ["1"]) []).Calm := by
  intro expression member
  simp only [Resolved.Statement.clockExpressions_query, Resolved.Query.simple_expressions,
    Resolved.QuerySource.first_expressions, Resolved.Output.scalar_parts, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact calm expression member
  · exact Resolved.Expr.calm_literal _


/-- For every condition whose expressions are quiet ({name}`Resolved.Expr.Quiet`) and every position, the
statement of the query {lit}`SELECT 1 FROM t WHERE p` that resolution gives is quiet
({name}`Resolved.Statement.Quiet`): the literal one is quiet, and the first source of a table has no
expression. Proof sketch: as for {name}`Resolved.Statement.Calm.selectOne`; the expressions of the statement
are the condition and the literal. -/
theorem Resolved.Statement.Quiet.selectOne (position : Nat) (condition : Option Resolved.Expr)
    (quiet : ∀ expression ∈ condition.toList, expression.Quiet) :
    (Resolved.Statement.query (Resolved.Query.simple [Resolved.QuerySource.first position] condition
      [.scalar (.literal (.integer 1))] ["1"]) []).Quiet := by
  intro expression member
  simp only [Resolved.Statement.clockExpressions_query, Resolved.Query.simple_expressions,
    Resolved.QuerySource.first_expressions, Resolved.Output.scalar_parts, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact quiet expression member
  · exact (Resolved.Expr.calm_literal _).quiet


end Belay.Sqlite.Model
