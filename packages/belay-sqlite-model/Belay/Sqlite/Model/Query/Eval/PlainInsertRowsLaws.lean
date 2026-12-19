module

import all Belay.Sqlite.Model.Query.Eval.CountOfLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryLaws
import all Belay.Sqlite.Model.Query.Eval.Subqueries
public import Belay.Sqlite.Model.Query.Eval.CountOfLaws
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Values.Exec

public section

set_option doc.verso true

/-! Scan membership and matching row counts after an insertion. -/

namespace Belay.Sqlite.Model

/-- For every table, the rows of a scan ({lit}`Resolved.sourceRows`) are a permutation of the
cells of its rows. Proof sketch: a scan is a permutation of the rows ({lit}`Table.scanRows_perm`). -/
theorem sourceRows_perm (table : Table) : (Resolved.sourceRows table).Perm (table.rows.map Row.values) := by
  unfold Resolved.sourceRows
  exact table.scanRows_perm.map _

/-- For every table and list of cells, the cells are a scanned row exactly when some stored row has
them. Proof sketch: {name}`sourceRows_perm` keeps membership. -/
theorem mem_sourceRows_iff (table : Table) (values : List Value) :
    values ∈ Resolved.sourceRows table ↔ ∃ row ∈ table.rows, row.values = values := by
  rw [(sourceRows_perm table).mem_iff]
  simp

/-- For every context, condition, table and row: if the condition is true for no scanned row of
the table and true for the cells of the new row, then it is true for exactly one scanned row of
the table with the new row appended ({lit}`Resolved.countMatching`). Proof sketch: the scan of the
longer table is a permutation of the old cells and the new cells; the filter of the old cells is
empty and the filter of the new cell list keeps it. -/
theorem countMatching_appended (context : Resolved.EvalContext) (condition : Option Resolved.Expr)
    (table : Table) (row : Row)
    (unmatched : ∀ values ∈ Resolved.sourceRows table,
      condition.all (fun expression => Resolved.truthy (expression.eval context values)) = false)
    (appendedMatches : condition.all (fun expression => Resolved.truthy (expression.eval context row.values)) = true) :
    Resolved.countMatching context condition { table with rows := table.rows ++ [row] } = 1 := by
  unfold Resolved.countMatching
  have perm := (sourceRows_perm { table with rows := table.rows ++ [row] }).filter
    (fun values => condition.all fun expression => Resolved.truthy (expression.eval context values))
  rw [perm.length_eq]
  simp only [List.map_append, List.map_cons, List.map_nil, List.filter_append]
  have empty : (table.rows.map Row.values).filter
      (fun values => condition.all fun expression => Resolved.truthy (expression.eval context values)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro values mem
    have := unmatched values ((mem_sourceRows_iff table values).2 (by simpa using mem))
    simp [this]
  rw [empty]
  simp [appendedMatches]

end Belay.Sqlite.Model
