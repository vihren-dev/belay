module

import Belay.Sqlite.Model.Mutation.Writes.UpsertRun
public import Belay.Sqlite.Model.Query.Exec -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! The NOT NULL and {lit}`STRICT` failures of the rows of a table, in the groups in which SQLite
checks them (SQLite 3.51, measured with the {lit}`sqlite3` shell):

* the early type check, only in a table with a generated column: the types of the ordinary
  columns, then those of the {lit}`VIRTUAL` columns;
* NOT NULL: the ordinary columns, then the generated columns;
* the late type check: the types of the {lit}`STORED` columns in a table with a generated column,
  and of every column in another table.

In each group the order is the column order. The late type check comes just before CHECK when the
write runs a CHECK constraint, and after the rowid check, before the unique keys, when it runs
none ({lit}`TableFailure.lean`). An INSERT runs every CHECK constraint; an UPDATE runs those that
read a column that it changes ({lit}`CatalogTable.updateRunsChecks`). -/

namespace Belay.Sqlite.Model

/-- One failure of a table that a write checks. For example, a NULL in the second column, which
is NOT NULL, is {lean}`TableFailure.notNull 1`. -/
inductive TableFailure where
  /-- The NOT NULL column at the position holds NULL. -/
  | notNull (column : Nat)
  /-- The value does not fit the type of the {lit}`STRICT` column at the position. -/
  | strictType (column : Nat) (value : Value)
  /-- The CHECK constraint with the label is false for a row. -/
  | check (label : String)
  /-- Two rows have the same rowid. -/
  | rowid
  /-- Two rows conflict on each unique key at the positions (in the list of the keys). -/
  | keys (failing : List Nat)
  deriving Repr, DecidableEq

/-- How a column gets its value: from the write, or generated {lit}`VIRTUAL` or {lit}`STORED`. -/
inductive ColumnKind where
  /-- A column that is not generated. -/
  | ordinary
  /-- A generated {lit}`VIRTUAL` column. -/
  | virtual
  /-- A generated {lit}`STORED` column. -/
  | stored
  deriving Repr, DecidableEq

/-- The kind of the column: ordinary, {lit}`VIRTUAL` or {lit}`STORED`. -/
def CatalogColumn.kind (column : CatalogColumn) : ColumnKind :=
  match column.generated with
  | none => .ordinary
  | some generated => if generated.stored then .stored else .virtual

/-- Whether the table has a generated column. -/
def CatalogTable.hasGenerated (shape : CatalogTable) : Bool := shape.columns.any (·.generated.isSome)

/-- Whether the table has a CHECK constraint ({name}`CatalogTable.allChecks`). -/
def CatalogTable.hasChecks (shape : CatalogTable) : Bool := !shape.allChecks.isEmpty

/-- Whether an UPDATE of the assigned positions runs a CHECK constraint of the table. SQLite runs
only the CHECK constraints that read a changed column ({name}`CatalogTable.changedColumns`), so a
constant CHECK does not run (SQLite 3.51, measured with the {lit}`sqlite3` shell). -/
def CatalogTable.updateRunsChecks (shape : CatalogTable) (assigned : List Nat) : Bool :=
  let changed := shape.changedColumns assigned
  shape.allChecks.any fun check => changed.any check.condition.readsColumn

namespace LiteralData

/-- The first column of a {lit}`STRICT` table, in column order, whose cell does not fit its type
({name}`StrictType.fits`), with the cell; none when every cell fits. -/
def strictColumn (shape : CatalogTable) (row : Row) : Option (Nat × Value) :=
  ((shape.columns.zip row.values).zipIdx.find? fun ((column, value), _) =>
    !column.strictType.all (·.fits value)).map fun ((_, value), position) => (position, value)

/-- The NOT NULL failure of each row, among the columns that pass {lit}`keep`: the first such NOT
NULL column that holds NULL, at its position in the table. -/
def nullFailuresWhere (keep : CatalogColumn → Bool) (table : Table) : List TableFailure :=
  table.rows.filterMap fun row => ((table.shape.columns.zip row.values).findIdx? fun (column, value) =>
    keep column && (column.notNull && value == .null)).map .notNull

/-- The {lit}`STRICT` failure of each row among the columns of the kind: the first such column
whose cell does not fit its type, at its position in the table, with the cell. -/
def strictFailuresOf (kind : ColumnKind) (table : Table) : List TableFailure :=
  table.rows.filterMap fun row => (((table.shape.columns.zip row.values).zipIdx.find? fun ((column, value), _) =>
    column.kind == kind && !column.strictType.all (·.fits value)).map fun ((_, value), position) => (position, value)).map
      fun (column, value) => .strictType column value

/-- The type failures that SQLite finds before NOT NULL: in a table with a generated column, those
of the ordinary columns, then those of the {lit}`VIRTUAL` columns; none in another table. -/
def earlyTypeFailures (table : Table) : List TableFailure :=
  if table.shape.hasGenerated then strictFailuresOf .ordinary table ++ strictFailuresOf .virtual table else []

/-- The type failures of SQLite's late type check: in a table with a generated column, those of the
{lit}`STORED` columns; in another table, those of every column, which are all ordinary. -/
def lateTypeFailures (table : Table) : List TableFailure :=
  if table.shape.hasGenerated then strictFailuresOf .stored table
  else strictFailuresOf .ordinary table ++ strictFailuresOf .virtual table ++ strictFailuresOf .stored table

/-- The NOT NULL failures: those of the ordinary columns, then those of the generated columns. -/
def notNullFailures (table : Table) : List TableFailure :=
  nullFailuresWhere (·.kind == .ordinary) table ++ nullFailuresWhere (!·.kind == .ordinary) table

/-- The NOT NULL failure of each row over every column ({name}`nullColumn`). -/
def allNullFailures (table : Table) : List TableFailure :=
  table.rows.filterMap fun row => (nullColumn table.shape.columns row.values).map .notNull

/-- The {lit}`STRICT` failure of each row over every column ({name}`strictColumn`). -/
def allStrictFailures (table : Table) : List TableFailure :=
  table.rows.filterMap fun row => (strictColumn table.shape row).map fun (column, value) => .strictType column value

end LiteralData
end Belay.Sqlite.Model
