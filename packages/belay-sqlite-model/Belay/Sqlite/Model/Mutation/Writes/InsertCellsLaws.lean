module

import all Belay.Sqlite.Model.Mutation.Writes.InsertCells

public import Belay.Sqlite.Model.Mutation.Writes.InsertCells

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- For every evaluation context, columns and rows whose cells are all values, the rows in
the context ({name}`rowsAt`) are those values: a script of known values reads nothing of the
context. -/
theorem rowsAt_values (context : EvalContext) (columns : List CatalogColumn) (rows : List (List Value)) :
    rowsAt context columns (rows.map (·.map Cell.value)) = rows := by
  have cells : ∀ (row : List Value),
      (row.map Cell.value).zipIdx.map (fun (cell, index) =>
        cell.valueAt context ((columns[index]?.map CatalogColumn.affinity).getD .blob)) = row := by
    intro row
    apply List.ext_getElem (by simp)
    intro index _ _
    simp [Cell.valueAt]
  simp only [rowsAt, List.map_map]
  conv => rhs; rw [← List.map_id rows]
  exact List.map_congr_left fun row _ => cells row

/-- Cell evaluation preserves the number of inserted rows.
Proof sketch: the evaluator maps each row once. -/
theorem rowsAt_length (context : EvalContext) (columns : List CatalogColumn) (rows : List (List Cell)) :
    (rowsAt context columns rows).length = rows.length := by simp [rowsAt]

end Belay.Sqlite.Model.Resolved
