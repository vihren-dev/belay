module

import Belay.Sqlite.Model.Expressions.ExprEvalLaws
import Belay.Sqlite.Model.Expressions.ExprFaultLaws
import all Belay.Sqlite.Model.Query.Eval.CorrelatedSubqueryRunLaws
import all Belay.Sqlite.Model.Query.Eval.JoinedRowsLaws
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
public import Belay.Sqlite.Model.Query.Eval.CorrelatedSubqueryRunLaws
public import Belay.Sqlite.Model.Query.Eval.JoinedRowsLaws
public import Belay.Sqlite.Model.Query.Eval.SubqueryContext

public section

set_option doc.verso true

/-! The evaluation of {lit}`probe IN (subquery)` and {lit}`EXISTS (subquery)` for one outer row (task 20261027), when
the context serves the subquery with the run of {name}`Belay.Sqlite.Model.Resolved.Query.oneTable`. The probe is any
expression, the result expression of the subquery is any expression, and the subquery has any optional {lit}`WHERE`
expression. The laws follow {name}`Belay.Sqlite.Model.Resolved.Expr.evaluate`, including the fault join and
{lit}`rowsCertain`. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every probe, context that serves subquery 0 with the run of {name}`Query.oneTable` for the outer row, and probe
value: if the probe has the value and no fault for the outer row ({lit}`probeValue`), and no expression of the subquery has a fallible call
({lit}`plain`) or a fault over the empty row or a joined row ({lit}`faultless`), the value of
{lit}`probe IN (SELECT e FROM u WHERE w)` ({name}`Expr.inQuery`, either polarity) is {name}`inValue` of the probe value
and of the values of {lit}`e` over the joined rows that {lit}`w` keeps, and its fault is none. A premise that fails
is not assumed. Proof sketch: the run has these values as its rows, no fault and
certain rows ({name}`Query.oneTable_subqueryRun`), so the fault join of the probe and the run is none. -/
theorem Expr.evaluate_inQuery_oneTable (context inner : EvalContext) (database : Database) (initial : Option Database)
    (position outer : Nat) (condition : Option Expr) (projection probe : Expr) (names : List String) (table : Table)
    (outerRow : List Value) (affinity : Option Affinity) (collation : Collation) (negated : Bool) (value : Value)
    (present : database.table position = some table)
    (plain : ∀ expression ∈ condition.toList ++ [projection], expression.any Expr.isFallibleCall = false)
    (faultless : ∀ row ∈ [] :: joinedRows outer outerRow table,
      ∀ expression ∈ condition.toList ++ [projection], (expression.evaluate inner row).2 = .none)
    (served : context.subqueries 0 outerRow =
      (Query.oneTable position outer condition [projection] names).subqueryRun inner database outerRow initial)
    (probeValue : probe.evaluate context outerRow = (value, .none)) :
    (Expr.inQuery probe 0 affinity collation negated).evaluate context outerRow =
      (inValue affinity collation negated value
        (((joinedRows outer outerRow table).filter (conditionKeeps condition inner)).map
          (fun row => projection.eval inner row)), .none) := by
  obtain ⟨rows, fault, certain⟩ := Query.oneTable_subqueryRun inner database initial position outer condition
    [projection] names table outerRow present plain faultless
  have probeResult := congrArg Prod.fst probeValue
  rw [Expr.evaluate_fst] at probeResult
  apply Prod.ext
  · simp [Expr.evaluate_fst, Expr.eval_inQuery, probeResult, served, rows, List.filterMap_map, Function.comp_def]
  · simp [Expr.fault_inQuery, probeValue, served, fault, certain, Fault.none_join]

/-- For every context that serves subquery 0 with the run of {name}`Query.oneTable` for the outer row, with any result
expressions, when no expression of the subquery has a fallible call ({lit}`plain`) or a fault over the empty row or a
joined row ({lit}`faultless`), the value of {lit}`EXISTS (SELECT … FROM u WHERE w)` is 1 when some joined row is kept by
{lit}`w`, else 0; its fault is none. Proof sketch: the run has a row for each kept joined row and no fault
({name}`Query.oneTable_subqueryRun`); it has a row exactly when a joined row is kept ({name}`isEmpty_filter_map`). -/
theorem Expr.evaluate_exists_oneTable (context inner : EvalContext) (database : Database) (initial : Option Database)
    (position outer : Nat) (condition : Option Expr) (projections : List Expr) (names : List String) (table : Table)
    (outerRow : List Value) (present : database.table position = some table)
    (plain : ∀ expression ∈ condition.toList ++ projections, expression.any Expr.isFallibleCall = false)
    (faultless : ∀ row ∈ [] :: joinedRows outer outerRow table,
      ∀ expression ∈ condition.toList ++ projections, (expression.evaluate inner row).2 = .none)
    (served : context.subqueries 0 outerRow =
      (Query.oneTable position outer condition projections names).subqueryRun inner database outerRow initial) :
    (Expr.exists 0).evaluate context outerRow =
      (truth ((joinedRows outer outerRow table).any (conditionKeeps condition inner)), .none) := by
  obtain ⟨rows, fault, _⟩ := Query.oneTable_subqueryRun inner database initial position outer condition projections
    names table outerRow present plain faultless
  apply Prod.ext
  · simp only [Expr.evaluate_fst, Expr.eval_exists, served, rows, isEmpty_filter_map, Bool.not_not]
  · simp [Expr.fault_exists, served, fault]

/-- The same for {lit}`NOT EXISTS (SELECT … FROM u WHERE w)`, under the same premises {lit}`plain` and
{lit}`faultless`: the value is 1 when no joined row is kept, else 0; the fault is none. Proof sketch: as for {name}`Expr.evaluate_exists_oneTable`, and NOT of a two-valued test is the other two-valued test. -/
theorem Expr.evaluate_notExists_oneTable (context inner : EvalContext) (database : Database)
    (initial : Option Database) (position outer : Nat) (condition : Option Expr) (projections : List Expr)
    (names : List String) (table : Table) (outerRow : List Value) (present : database.table position = some table)
    (plain : ∀ expression ∈ condition.toList ++ projections, expression.any Expr.isFallibleCall = false)
    (faultless : ∀ row ∈ [] :: joinedRows outer outerRow table,
      ∀ expression ∈ condition.toList ++ projections, (expression.evaluate inner row).2 = .none)
    (served : context.subqueries 0 outerRow =
      (Query.oneTable position outer condition projections names).subqueryRun inner database outerRow initial) :
    (Expr.not (.exists 0)).evaluate context outerRow =
      (truth (!(joinedRows outer outerRow table).any (conditionKeeps condition inner)), .none) := by
  have found := Expr.evaluate_exists_oneTable context inner database initial position outer condition
    projections names table outerRow present plain faultless served
  have value := congrArg Prod.fst found
  rw [Expr.evaluate_fst] at value
  apply Prod.ext
  · simp [Expr.evaluate_fst, Expr.eval_not, value, not_truth]
  · rw [Expr.fault_not, found]

end Belay.Sqlite.Model.Resolved
