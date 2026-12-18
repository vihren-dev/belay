module

public import Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
public import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
public import Belay.Sqlite.Model.Query.Eval.NestedDispatch
public import Belay.Sqlite.Model.Resolution.Select.OneTableLaws
import Belay.Sqlite.Model.Forms.QuerySourceLaws
import all Belay.Sqlite.Model.Query.Calm.ExprCalmLaws
import all Belay.Sqlite.Model.Query.Calm.ExpressionAdmission
import all Belay.Sqlite.Model.Query.Calm.OneTableStatementOutputLaws
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import all Belay.Sqlite.Model.Query.Eval.CorrelatedSubqueryRunLaws
import all Belay.Sqlite.Model.Query.Eval.NestedDispatch
import all Belay.Sqlite.Model.Query.Eval.NestedQuery

public section

set_option doc.verso true

/-! Clock independence of column probes. -/

namespace Belay.Sqlite.Model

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
