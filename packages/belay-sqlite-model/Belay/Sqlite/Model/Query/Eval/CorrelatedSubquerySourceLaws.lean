module

public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.SubqueryContext
import Belay.Sqlite.Model.Expressions.ExprFaultRulesLaws
import Belay.Sqlite.Model.Forms.QuerySourceLaws
import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryJoins
import all Belay.Sqlite.Model.Query.Eval.QueryLaws
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.SettledRun
import all Belay.Sqlite.Model.Query.Eval.StatementContextLaws
import all Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
import all Belay.Sqlite.Model.Query.Eval.Subqueries
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext

public section

set_option doc.verso true

/-! A correlated subquery reads the outer row at a fixed width. The first
table source appends each of its rows to those outer cells in scan order. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every width and outer row, the outer cells that a subquery sees have exactly the width {lit}`outer`. Proof
sketch: the row is cut at the width or filled with NULL up to it; arithmetic on the lengths. -/
theorem outerCells_length (outer : Nat) (outerRow : List Value) : (outerCells outer outerRow).length = outer := by
  simp only [outerCells, List.length_append, List.length_take, List.length_replicate]
  omega

/-- For every width, outer row and position inside the width, the outer cells that a subquery sees have at the
position the cell of the outer row, or NULL past the end of the row. Proof sketch: inside the row the cut keeps the
cell; past the end both sides are NULL. -/
theorem outerCells_getD (outer : Nat) (outerRow : List Value) {key : Nat} (inside : key < outer) :
    (outerCells outer outerRow).getD key .null = outerRow.getD key .null := by
  unfold outerCells
  by_cases within : key < outerRow.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_take]; omega),
      List.getElem?_take_of_lt inside, ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : outerRow.length ≤ key)]
    by_cases past : outerRow.length ≤ outer
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.getElem?_replicate]
      split <;> rfl
    · omega

/-- For every query whose only source is the table at a position as an inner join without a condition, every
outer row, every database with that table, and every optional initial database, the source rows of the query
for the outer row are the rows of the table in scan order, each after the outer cells
({name}`outerCells`), with no fault. Proof sketch: unfold the join of the one source; with
no condition every row of the table joins the one row of outer cells. -/
theorem Query.sourceAfter_first (context : EvalContext) (database : Database) (initial : Option Database)
    (query : Query) (position : Nat) (table : Table) (outerRow : List Value)
    (sources : query.sources = [QuerySource.first position]) (present : database.table position = some table) :
    query.sourceAfter context outerRow database initial =
      some { rows := (sourceRows table).map (fun cells => outerCells query.outer outerRow ++ cells)
             width := (outerCells query.outer outerRow).length + table.shape.columns.length
             fault := .none
             outer := outerCells query.outer outerRow } := by
  simp [Query.sourceAfter, outerCells, sources, List.foldlM, QuerySource.join, QuerySource.first_eq,
    QuerySource.joinTable, joinRows, joinRow, joinMatches, QuerySource.matches, bind, Option.bind, pure, present]

end Belay.Sqlite.Model.Resolved

namespace Belay.Sqlite.Model.PlainDeleteCoverage

-- The private name occurs in the inherited type of inProjection.
set_option backward.privateInPublic true in
/-- The inner SELECT of an IN test reads one column from one table. -/
private def projection (source column outer : Nat) (name : String) : Resolved.Query :=
  { Resolved.Query.simple [.first source] none [.scalar (.column column)] [name] with outer }

-- The inherited public statement names the private projection. Keep both its
-- type and the helper's private visibility during the module conversion.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- An IN or NOT IN filter over a column and a single-column table scan has no fault on any
outer row when the source table exists. Proof sketch: the inner scan has no fault and its
unlimited window fixes the multiset of values. -/
theorem inProjection (db : Model.Database) (table : Table)
    (clock : Int) (counters : Counters) (parameters : List Value)
    (source column outer lhs : Nat) (name : String) (affinity : Option Affinity) (collation : Collation)
    (negated : Bool) (present : db.table source = some table) (row : List Value) :
    (some (Resolved.Expr.inQuery (.column lhs) 0 affinity collation negated)).toList.any
      (·.mayFailOn (Resolved.statementContext clock counters parameters db [projection source column outer name]) row) = false := by
  let q := projection source column outer name
  let ctx : Resolved.EvalContext := { Resolved.EvalContext.plain clock with parameters, counters }
  have expressions : q.expressions = [.column column] := by
    simp [q, projection, Resolved.Query.expressions_outer, Resolved.Query.simple_expressions,
      Resolved.QuerySource.first_expressions, Resolved.Output.scalar_parts]
  have run := Resolved.Query.subqueryRun_of_faultless ctx db row none (query := q)
    (by simp [q, projection, Resolved.Query.simple_eq])
    (by simp [q, projection, Resolved.Query.simple_eq])
    (by simp [q, projection, Resolved.Query.simple_eq])
    (Resolved.Query.sourceAfter_first ctx db none q source _ row
      (by simp [q, projection, Resolved.Query.simple_eq]) present) rfl
    (by simp [expressions, Resolved.Expr.column_not_fallible])
    (fun r _ e member => by
      rw [expressions] at member
      simp only [List.mem_singleton] at member
      subst e
      exact Resolved.Expr.fault_column _ _ _)
    (by simp [Resolved.Query.fails, q, projection, Resolved.Query.simple_eq])
    (by simp [Resolved.Query.distinctRowsCertain, q, projection, Resolved.Query.simple_eq])
  simp only [Option.toList_some, List.any_cons, List.any_nil, Resolved.Expr.mayFailOn_eq,
    Resolved.Expr.fault_inQuery, Resolved.Expr.fault_column, Resolved.Fault.none_join]
  change ((if (q.subqueryRun ctx db row).rowsCertain then
    (q.subqueryRun ctx db row).fault else .may) != .none || false) = false
  rw [run]
  simp [q, projection, Resolved.Query.simple_eq]
  rfl

end Belay.Sqlite.Model.PlainDeleteCoverage
