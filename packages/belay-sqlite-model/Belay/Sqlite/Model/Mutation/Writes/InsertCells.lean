module

public import Belay.Sqlite.Model.Query.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- The value of an INSERT cell in an evaluation context, for a column of the affinity: a value
cell is its value, which resolution stored already; an expression cell is the value of its
expression in the context, which reads no column, stored with the affinity
({name}`Value.store`). -/
def Cell.valueAt (context : EvalContext) (affinity : Affinity) : Cell → Value
  | .value stored => stored
  | .expression term => Value.store affinity (term.eval context [])

/-- The rows of an INSERT in an evaluation context: each cell's value ({name}`Cell.valueAt`) for the
affinity of its column; a cell past the last column has BLOB affinity. -/
def rowsAt (context : EvalContext) (columns : List CatalogColumn) (rows : List (List Cell)) : List (List Value) :=
  rows.map fun row => row.zipIdx.map fun (cell, index) =>
    cell.valueAt context ((columns[index]?.map CatalogColumn.affinity).getD .blob)

/-- Whether no expression cell of the rows of an INSERT may fail in the statement's context,
over the row without cells that SQLite evaluates them over: a subquery that it names has a
value that the model describes ({name}`Resolved.Fault.may` otherwise). -/
def cellsReady (context : Resolved.EvalContext) (rows : List (List Resolved.Cell)) : Bool :=
  !Resolved.anyMayFail context [[]] (rows.flatten.filterMap Resolved.Cell.expression?)

end Belay.Sqlite.Model.Resolved
