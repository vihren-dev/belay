module

public import Belay.Sqlite.Model.Catalog.StrictTypes
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The column types of a {lit}`STRICT` table (ADR 0014, D6): the six types that SQLite
admits, and which storage classes each stores. -/

namespace Belay.Sqlite.Model

/-- The strict type of a declared type as SQLite reports it ({lit}`reportedType`, which
writes the six names in capitals), or none for any other type, which a {lit}`STRICT` table
refuses. -/
def StrictType.ofReported : Option String → Option StrictType
  | some "INT" => some .int
  | some "INTEGER" => some .integer
  | some "REAL" => some .real
  | some "TEXT" => some .text
  | some "BLOB" => some .blob
  | some "ANY" => some .any
  | some _ | none => none

/-- Whether a column of the type stores the value, after the column's affinity applies:
NULL fits every type, {lit}`INT` and {lit}`INTEGER` take integers, {lit}`REAL` integers and
reals, {lit}`TEXT` text, {lit}`BLOB` blobs, and {lit}`ANY` every value (checked natively with
3.51.0). -/
def StrictType.fits : StrictType → Value → Bool
  | _, .null => true
  | .int, .integer _ | .integer, .integer _ => true
  | .real, .integer _ | .real, .real _ => true
  | .text, .text _ | .blob, .blob _ | .any, _ => true
  | .int, .real _ | .int, .text _ | .int, .blob _ | .integer, .real _ | .integer, .text _ | .integer, .blob _
  | .real, .text _ | .real, .blob _ | .text, .integer _ | .text, .real _ | .text, .blob _
  | .blob, .integer _ | .blob, .real _ | .blob, .text _ => false

/-- The name of a {lit}`STRICT` type in SQLite's messages ({lit}`sqlite3StdType`).
{assert}`StrictType.int.name = "INT"`. -/
def StrictType.name : StrictType → String
  | .int => "INT" | .integer => "INTEGER" | .real => "REAL" | .text => "TEXT" | .blob => "BLOB" | .any => "ANY"

end Belay.Sqlite.Model
