module

public import Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Eval.NestedDispatch
public import Belay.Sqlite.Model.Resolution.Ddl.TableInfoLaws
public import Belay.Sqlite.Model.Resolution.Select.CorrelatedQueryLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Resolution.Select.QueryAssemblyLaws
import Belay.Sqlite.Model.Resolution.Write.BackfillLaws
import all Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import all Belay.Sqlite.Model.Query.Eval.InPredicateLaws
import all Belay.Sqlite.Model.Query.Eval.NestedDispatch
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Eval.ScanLaws
import all Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws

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

/-! Single table reads with calm subqueries and bound parameters. -/

/-- For every position, condition, column expression and names, the expressions of the simple query of the first
source of a table with that one result column are its condition, if any, and the expression of the column. Proof
sketch: the definitions compute. -/
theorem Resolved.Query.simple_first_expressions (position : Nat) (condition : Option Resolved.Expr)
    (value : Resolved.Expr) (names : List String) :
    (Resolved.Query.simple [Resolved.QuerySource.first position] condition [.scalar value] names).expressions =
      condition.toList ++ [value] := by
  simp [Resolved.Query.simple_expressions, Resolved.QuerySource.first_expressions, Resolved.Output.scalar_parts]

/-- For every calm condition {lit}`c`, every calm condition {lit}`p` of the subquery and every calm column
expression {lit}`e`, the statement {lit}`SELECT 1 WHERE c` with the one subquery {lit}`SELECT e FROM t WHERE p`
that resolution gives is calm ({name}`Resolved.Statement.Calm`). For {lit}`EXISTS`, {lit}`e` is the literal one.
Proof sketch: the expressions of the statement are {lit}`c`, the literal one of the statement's query, {lit}`p`
and {lit}`e` ({name}`Resolved.Query.simple_first_expressions`); the first source of a table has no expression. -/
theorem Resolved.Statement.Calm.selectOne_subquery (position : Nat) (main : Resolved.Expr)
    (subCondition : Option Resolved.Expr) (value : Resolved.Expr) (names : List String) (mainCalm : main.Calm)
    (subCalm : ∀ expression ∈ subCondition.toList, expression.Calm) (valueCalm : value.Calm) :
    (Resolved.Statement.query (Resolved.Query.selectOneWhere main)
      [Resolved.Query.simple [Resolved.QuerySource.first position] subCondition [.scalar value] names]).Calm := by
  intro expression member
  simp only [Resolved.Statement.clockExpressions_query, Resolved.Query.selectOneWhere_expressions,
    Resolved.Query.simple_first_expressions, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl) | member | rfl
  · exact mainCalm
  · exact Resolved.Expr.calm_literal _
  · exact subCalm expression member
  · exact valueCalm

/-- For every quiet condition {lit}`c`, every quiet condition {lit}`p` of the subquery and every quiet column
expression {lit}`e`, the statement {lit}`SELECT 1 WHERE c` with the one subquery {lit}`SELECT e FROM t WHERE p`
that resolution gives is quiet ({name}`Resolved.Statement.Quiet`). Proof sketch: as for
{name}`Resolved.Statement.Calm.selectOne_subquery`. -/
theorem Resolved.Statement.Quiet.selectOne_subquery (position : Nat) (main : Resolved.Expr)
    (subCondition : Option Resolved.Expr) (value : Resolved.Expr) (names : List String) (mainQuiet : main.Quiet)
    (subQuiet : ∀ expression ∈ subCondition.toList, expression.Quiet) (valueQuiet : value.Quiet) :
    (Resolved.Statement.query (Resolved.Query.selectOneWhere main)
      [Resolved.Query.simple [Resolved.QuerySource.first position] subCondition [.scalar value] names]).Quiet := by
  have literal : (Resolved.Expr.literal (.integer 1)).Quiet := by
    exact (Resolved.Expr.calm_literal _).quiet
  intro expression member
  simp only [Resolved.Statement.clockExpressions_query, Resolved.Query.selectOneWhere_expressions,
    Resolved.Query.simple_first_expressions, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl) | member | rfl
  · exact mainQuiet
  · exact literal
  · exact subQuiet expression member
  · exact valueQuiet

/-- For every calm condition {lit}`c` and every calm condition of the subquery, the statement
{lit}`SELECT 1 WHERE c` with the count query of the first source of a table as its one subquery is calm
({name}`Resolved.Statement.Calm`). Proof sketch: the expressions of the statement are the condition, the
literal one, and the condition of the subquery ({name}`Resolved.Query.countOf_expressions`); the first
source has no expression. -/
theorem Resolved.Statement.Calm.selectOne_count (position : Nat) (main : Resolved.Expr) (subCondition : Option Resolved.Expr)
    (name : String) (mainCalm : main.Calm) (subCalm : ∀ expression ∈ subCondition.toList, expression.Calm) :
    (Resolved.Statement.query (Resolved.Query.selectOneWhere main)
      [Resolved.Query.countOf [Resolved.QuerySource.first position] subCondition name]).Calm := by
  intro expression member
  simp only [Resolved.Statement.clockExpressions_query, Resolved.Query.selectOneWhere_expressions,
    Resolved.Query.countOf_expressions, Resolved.QuerySource.first_expressions,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl) | member
  · exact mainCalm
  · exact Resolved.Expr.calm_literal _
  · exact subCalm expression member

/-! Calm pragma reads and quiet SELECT statements without FROM. -/

namespace Resolved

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

end Resolved

/-! Conditions for a calm aggregate read from a single table. -/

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

/-! Clock independence of a single table projection. -/

/-- For every statement of {name}`Resolved.Query.oneTable` with one subquery, the statement is calm
({name}`Resolved.Statement.Calm`) when its condition, its result expressions and the expressions of the subquery are
calm ({name}`Resolved.Expr.Calm`). Proof sketch: the expressions of the statement are the condition, the result
expressions and the expressions of the subquery. -/
theorem Resolved.Query.oneTable_calm (position : Nat) (condition : Option Resolved.Expr)
    (projections : List Resolved.Expr) (names : List String) (inner : Resolved.Query)
    (conditionCalm : ∀ expression ∈ condition.toList, expression.Calm)
    (projectionsCalm : ∀ expression ∈ projections, expression.Calm)
    (innerCalm : ∀ expression ∈ inner.expressions, expression.Calm) :
    (Resolved.Statement.query (Resolved.Query.oneTable position 0 condition projections names) [inner]).Calm := by
  intro expression member
  simp only [Resolved.Statement.clockExpressions_query, Resolved.Query.oneTable_expressions, List.mem_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at member
  rcases member with (member | member) | member
  · exact conditionCalm expression member
  · exact projectionsCalm expression member
  · exact innerCalm expression member

/-! Clock independence of column probes. -/

/-- The expressions of the subquery {lit}`SELECT c FROM u` of an {lit}`IN` test are calm
({name}`Resolved.Expr.Calm`). Proof sketch: the one expression is a column ({name}`Resolved.Expr.calm_column`). -/
theorem Resolved.Query.inColumn_calm (table outer column : Nat) (names : List String) :
    ∀ expression ∈ (Resolved.Query.oneTable table outer none [.column (outer + column)] names).expressions,
      expression.Calm := by
  intro expression member
  rw [Resolved.Query.oneTable_expressions] at member
  simp only [Option.toList_none, List.nil_append, List.mem_singleton] at member
  subst member
  exact Resolved.Expr.calm_column _

/-- The expressions of the correlated subquery {lit}`SELECT 1 FROM u WHERE u.c = x` are calm. Proof sketch: they are a
comparison of two columns ({name}`Resolved.Expr.calm_compare`) and a literal. -/
theorem Resolved.Query.equalsColumn_calm (table outer column key : Nat) (affinity : Option Affinity)
    (collation : Collation) (names : List String) :
    ∀ expression ∈ (Resolved.Query.oneTable table outer
      (some (.compare .eq affinity (.column (outer + column)) (.column key) collation)) [.literal (.integer 1)]
      names).expressions, expression.Calm := by
  intro expression member
  rw [Resolved.Query.oneTable_expressions] at member
  simp only [Option.toList_some, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    at member
  rcases member with rfl | rfl
  · exact (Resolved.Expr.calm_compare ..).mpr ⟨Resolved.Expr.calm_column _, Resolved.Expr.calm_column _⟩
  · exact Resolved.Expr.calm_literal _

/-- A one-table scan with one plain table subquery uses direct block evaluation.
Proof sketch: both scans are unwindowed and the outer source has no child index. -/
theorem Resolved.Query.oneTable_scans (position : Nat) (condition : Option Resolved.Expr)
    (columns : List Resolved.Expr) (names : List String) (inner outer : Nat)
    (filter : Option Resolved.Expr) (projections : List Resolved.Expr) (labels : List String)
    (calm : (Resolved.Statement.query (.oneTable position 0 condition columns names)
      [.oneTable inner outer filter projections labels]).Calm) :
    let q := Resolved.Query.oneTable position 0 condition columns names
    let subs := [Resolved.Query.oneTable inner outer filter projections labels]
    q.plainScans subs = true ∧ q.usesBlock subs = true := by
  intro q subs
  have plain : Resolved.subqueriesPlain (q.nestedSubqueries subs) = true := calm.subqueries_plain
  simp only [Resolved.Query.plainScans, Resolved.Query.usesBlock, plain]
  simp [q, subs, Resolved.Query.plainScan, Resolved.Query.childIndices, Resolved.Query.oneTable_eq,
    Resolved.Query.simple_eq, Resolved.QuerySource.first_eq]

end Belay.Sqlite.Model
