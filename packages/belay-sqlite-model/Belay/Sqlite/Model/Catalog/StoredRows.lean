module

import Belay.Sqlite.Model.Catalog.DatabaseFacts -- shake: keep (Verso reference to Row.Stored)
public import Belay.Sqlite.Model.Catalog.Database

public section

set_option doc.verso true

/-! Storage and rowid tests shared by write admission and database checks. -/

namespace Belay.Sqlite.Model.LiteralData

/-- Whether a value is in the stored form of an affinity: {name}`Value.store` keeps it.
This is the form of every cell that SQLite stores ({name}`Row.Stored`).
For example, the integer 5 already has the stored form for INTEGER affinity. -/
def storedForm (affinity : Affinity) (value : Value) : Bool := Value.store affinity value == value

/-- Whether the rows of the table have distinct rowids. A write whose result has two rows
with one rowid fails, as SQLite's unique constraint of a rowid alias fails: only an
explicit alias value can repeat a rowid. -/
def rowidsDistinct (table : Table) : Bool := decide (table.rows.map Row.rowid).Nodup

end Belay.Sqlite.Model.LiteralData
