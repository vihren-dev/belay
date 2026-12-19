module

import Belay.Sqlite.Model.Mutation.Writes.RowUpdate
public import Belay.Sqlite.Model.Query.Exec -- shake: keep

public section

set_option doc.verso true

/-! Where the model describes the JSON failures of a statement (ADR 0012, amendment 5,
slice 6b), as a part of the supported-subset check {lit}`statementReady`. A query is
ready when the fault of its run is not {lit}`may` ({lit}`Query.run`). A write is ready only when no
call of its conditions and values may fail: the model gives a write no function error. A
fallible call is a JSON call or a function that can fail ({lit}`Resolved.Expr.isFallibleCall`).
Each check also evaluates the expressions over the row with no cells, which reads NULL
in every column, because SQLite evaluates a constant {lit}`WHERE` term once before it
reads the rows. -/

namespace Belay.Sqlite.Model

/-- Whether an UPDATE over the table is ready: no call of {lit}`WHERE` may fail
over a row of the table or over the empty row, no call of a {lit}`SET` value may
fail over a row that {lit}`WHERE` selects, and no {lit}`RETURNING` expression has a
fallible call. -/
def updateJsonReady (context : Resolved.EvalContext) (table : Table) (assignments : List (Nat × Resolved.Expr))
    (filter : Option Resolved.Expr) (returning : List (Resolved.Expr × String)) : Bool :=
  let rows := table.rows.map Row.values
  let chosen := (table.rows.filter (LiteralData.selected context filter)).map Row.values
  !Resolved.anyMayFail context ([] :: rows) filter.toList &&
  !Resolved.anyMayFail context chosen (assignments.map (·.2)) &&
  !(returningExpressions returning).any (·.any Resolved.Expr.isFallibleCall)

/-- Whether a DELETE over the table is ready: no call of {lit}`WHERE` may fail over
a row of the table or over the empty row, and no {lit}`RETURNING` expression has a
fallible call. -/
def deleteJsonReady (context : Resolved.EvalContext) (table : Table) (filter : Option Resolved.Expr)
    (returning : List (Resolved.Expr × String)) : Bool :=
  !Resolved.anyMayFail context ([] :: table.rows.map Row.values) filter.toList &&
  !(returningExpressions returning).any (·.any Resolved.Expr.isFallibleCall)

end Belay.Sqlite.Model
