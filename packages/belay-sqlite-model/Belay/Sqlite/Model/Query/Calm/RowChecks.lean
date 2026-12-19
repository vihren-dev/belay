module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The checks shared by stored rows and read-only integrity pragmas. -/

namespace Belay.Sqlite.Model.LiteralData

/-- Read the cell at a column position, or {name}`Option.none` for a missing cell,
so a malformed row cannot supply an invented value. -/
def read (row : Row) (position : Nat) : Option Value := row.values[position]?

/-- Whether two stored key cells conflict: neither is NULL, and they are equal under
SQLite's comparison with the collation ({name}`Collation.compare`, {lit}`BINARY` when none
is given), so numbers by value, TEXT by its collation, BLOB by bytes, and values of
different storage classes never. Two copies of the text {lit}`a` conflict,
and two NULL cells never conflict. -/
def keyCellsEqual (first second : Value) (collation : Collation := .binary) : Bool :=
  first != .null && second != .null && collation.compare first second == .eq

/-- The value of a key term in a row: the cell of a column, or the value of an expression
over the row. Key expressions read no clock, so they evaluate at clock 0. A missing cell
gives {name}`Option.none`. -/
def termValue (row : Row) : KeyTerm → Option Value
  | .column position => read row position
  | .expression value => some (value.eval (.plain 0) row.values)

/-- Whether a key constrains the row: always for a key without filter, and for a partial
unique index when its filter is true for the row ({name}`Resolved.truthy`; NULL is not
true). -/
def keyApplies (key : UniqueKey) (row : Row) : Bool :=
  match key.filter with
  | none => true
  | some filter => Resolved.truthy (filter.eval (.plain 0) row.values)

/-- Whether a row satisfies a CHECK constraint: its condition is not false on the row, so
NULL passes (R-34109-39108). The value counts as a number, as {lit}`CAST AS NUMERIC` reads it
({name}`Resolved.truthy`, R-55435-14303). The model admits only CHECK conditions that read no clock,
so they evaluate at clock 0. -/
def checkHolds (row : Row) (check : CheckConstraint) : Bool :=
  let value := check.condition.eval (.plain 0) row.values
  value.isNull || Resolved.truthy value

/-- Whether a row satisfies every CHECK constraint of the table
({name}`CatalogTable.allChecks`); a table without CHECK constraints accepts every row. -/
def checksHold (shape : CatalogTable) (row : Row) : Bool :=
  shape.allChecks.all (checkHolds row)

end Belay.Sqlite.Model.LiteralData
