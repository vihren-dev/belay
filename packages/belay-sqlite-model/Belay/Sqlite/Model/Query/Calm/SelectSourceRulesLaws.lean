module

import Belay.Sqlite.Model.Query.Calm.ExprCalmLaws
import Belay.Sqlite.Model.Resolution.Select.QueryExpressionsLaws
import Belay.Sqlite.Model.Resolution.Write.StatementExpressionsLaws
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import all Belay.Sqlite.Model.Query.Calm.StatementQuietLaws
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Calm.StatementQuietLaws
public import Belay.Sqlite.Model.Resolution.Ddl.TableInfoSourceLaws

public section

set_option doc.verso true

/-! Calm pragma reads and quiet SELECT statements without FROM. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every pragma rows and condition that is calm, the statement of the simple query of the pragma source with that
condition and the literal one is calm ({name}`Resolved.Statement.Calm`). Proof sketch: the expressions of the statement are
the condition and the literal, and a pragma source has no expression. -/
theorem Statement.Calm.selectOne_pragma (pragma : Resolved.PragmaRows) (condition : Option Resolved.Expr)
    (calm : ∀ expression ∈ condition.toList, expression.Calm) :
    (Resolved.Statement.query (Resolved.Query.simple [Resolved.QuerySource.pragma pragma] condition
      [.scalar (.literal (.integer 1))] ["1"]) []).Calm := by
  intro expression member
  simp only [Statement.clockExpressions_query, Query.simple_expressions,
    QuerySource.pragma_expressions, Output.scalar_parts, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact calm expression member
  · exact Expr.calm_literal _


/-- For every optional condition {lit}`c`, expression {lit}`e` and output names: when each part of
{lit}`c` and {lit}`e` are quiet ({name}`Expr.Quiet`), the statement {lit}`SELECT e WHERE c` without
{lit}`FROM` is quiet. Proof sketch: the expressions of the statement are {lit}`c` and {lit}`e`. -/
theorem Statement.Quiet.selectNoFrom (condition : Option Expr) (expression : Expr) (names : List String)
    (conditionQuiet : ∀ part ∈ condition.toList, part.Quiet) (quiet : expression.Quiet) :
    (Statement.query (Query.simple [] condition [.scalar expression] names) []).Quiet := by
  intro part member
  simp only [Statement.clockExpressions_query, Query.simple_expressions,
    Output.scalar_parts, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact conditionQuiet part member
  · exact quiet


end Belay.Sqlite.Model.Resolved
