module

public import Belay.Sqlite.Model.Mutation.Writes.RowCheckOrder
import Belay.Sqlite.Model.Mutation.Writes.LiteralData
public import Belay.Sqlite.Model.Query.Exec -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! What fails in a table that a write checks, read off the checks of
{name}`Belay.Sqlite.Model.LiteralData.constraints` and
{name}`Belay.Sqlite.Model.LiteralData.rowidsDistinct`, so that a message can name the
constraint. The failures are in SQLite's order of checks for one row (SQLite 3.51, measured with
the {lit}`sqlite3` shell): the early types and NOT NULL ({lit}`RowCheckOrder.lean`), the late
types when the write runs a CHECK constraint, CHECK, the rowid, the late types when the write runs
no CHECK constraint, and the unique keys. -/

namespace Belay.Sqlite.Model

namespace LiteralData

/-- The first CHECK constraint of the table, in the order of {name}`CatalogTable.allChecks`, that
the row fails ({name}`checkHolds`); none when the row passes them all. -/
def failingCheck (shape : CatalogTable) (row : Row) : Option CheckConstraint :=
  shape.allChecks.find? fun check => !checkHolds row check

/-- The positions of the keys on which two rows of the table conflict ({name}`uniqueRows`), in
the order of the keys. -/
def failingKeys (keys : List UniqueKey) (table : Table) : List Nat :=
  (keys.zipIdx.filter fun (key, _) => !uniqueRows key table.rows).map (·.2)

/-- The failures that SQLite finds before the rowid check, in its order: the early types
({name}`earlyTypeFailures`), NOT NULL ({name}`notNullFailures`), the late types
({name}`lateTypeFailures`) when {lit}`lateFirst` is {lean}`true`, and the CHECK constraint of each
row ({name}`failingCheck`). {lit}`lateFirst` says whether the write runs a CHECK constraint
({name}`CatalogTable.hasChecks` for an INSERT, {name}`CatalogTable.updateRunsChecks` for an
UPDATE). -/
def beforeRowidFailures (lateFirst : Bool) (table : Table) : List TableFailure :=
  earlyTypeFailures table ++ notNullFailures table ++ (if lateFirst then lateTypeFailures table else []) ++
  table.rows.filterMap (fun row => (failingCheck table.shape row).map (.check ·.label))

/-- The failures that SQLite finds after the rowid check and before the keys: the late types
({name}`lateTypeFailures`) when {lit}`lateFirst` is {lean}`false`. -/
def afterRowidFailures (lateFirst : Bool) (table : Table) : List TableFailure :=
  if lateFirst then [] else lateTypeFailures table

/-- Every failure of the table, in SQLite's order: {name}`beforeRowidFailures`, a repeated rowid
({name}`rowidsDistinct`), {name}`afterRowidFailures`, and the keys that fail
({name}`failingKeys`), if any. -/
def tableFailuresWith (lateFirst : Bool) (keys : List UniqueKey) (table : Table) : List TableFailure :=
  beforeRowidFailures lateFirst table ++ (if rowidsDistinct table then [] else [.rowid]) ++
  afterRowidFailures lateFirst table ++ (match failingKeys keys table with | [] => [] | failing@(_ :: _) => [.keys failing])

/-- Every failure of the table for a write that runs each CHECK constraint, as an INSERT does
({name}`tableFailuresWith` of {name}`CatalogTable.hasChecks`). -/
def tableFailures (keys : List UniqueKey) (table : Table) : List TableFailure :=
  tableFailuresWith table.shape.hasChecks keys table

/-- The first failure of the table ({name}`tableFailuresWith`), none when the table has none. -/
def firstFailureWith (lateFirst : Bool) (keys : List UniqueKey) (table : Table) : Option TableFailure :=
  (tableFailuresWith lateFirst keys table).head?

/-- The first failure of the table ({name}`tableFailures`), none when the table has none. -/
def firstFailure (keys : List UniqueKey) (table : Table) : Option TableFailure :=
  firstFailureWith table.shape.hasChecks keys table

/-- The failure of one row by itself: the first NOT NULL, {lit}`STRICT` or CHECK failure, in
SQLite's order ({name}`firstFailure` of a table of the row alone, with no key). SQLite checks
these before the keys of the row. -/
def rowFailure (shape : CatalogTable) (row : Row) : Option TableFailure :=
  firstFailure [] { shape, rows := [row] }

end LiteralData
end Belay.Sqlite.Model
