module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralData

import all Belay.Sqlite.Model.Mutation.Writes.LiteralData

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- The facts that the rows of an INSERT must have for the statement to succeed, for a list of keys, the
target table and the full rows to write. In plain words, the conditions are of three kinds:
* on the rows to write alone: no row has a rowid alias cell that is neither NULL nor an integer
  ({name}`LiteralData.aliasMismatch`), and every row has one cell for each column and every cell is in stored
  form ({name}`LiteralData.storedForm`);
* on the shape of the table alone: the rowid alias, if any, is an integer column
  ({name}`LiteralData.aliasReady`);
* on the table after appending the rows one after the other ({name}`LiteralData.inserted`), so also against
  the rows that the table has: the rows meet NOT NULL ({name}`LiteralData.notNullRows`), the types of a STRICT
  table ({name}`LiteralData.typedRows`), every CHECK constraint ({name}`LiteralData.checkedRows`) and every
  unique key ({name}`LiteralData.keysUnique`), the rowids are distinct ({name}`LiteralData.rowidsDistinct`),
  and they are signed 64-bit integers ({name}`LiteralData.boundedInteger`).
The structure requires nothing of the existing rows beyond what the final table needs. -/
structure InsertFits (keys : List UniqueKey) (table : Table) (values : List (List Value)) : Prop where
  /-- No row has an alias cell that SQLite refuses. -/
  aliasFree : ∀ row ∈ values, LiteralData.aliasMismatch table.shape row = false
  /-- The rowid alias is an integer column, if the table has one. -/
  aliasInteger : LiteralData.aliasReady table.shape = true
  /-- Every row has one stored cell for each column. -/
  stored : values.all (fun row => row.length == table.shape.columns.length &&
    (table.shape.columns.zip row).all fun (column, value) => LiteralData.storedForm column.affinity value) = true
  /-- The table with the rows has no NULL in a NOT NULL column. -/
  notNull : LiteralData.notNullRows (LiteralData.inserted table values) = true
  /-- The table with the rows has only cells that fit the STRICT types. -/
  typed : LiteralData.typedRows (LiteralData.inserted table values) = true
  /-- The table with the rows meets every CHECK constraint. -/
  checked : LiteralData.checkedRows (LiteralData.inserted table values) = true
  /-- The table with the rows has no two rows that conflict on a key. -/
  keysDistinct : LiteralData.keysUnique keys (LiteralData.inserted table values) = true
  /-- The table with the rows has distinct rowids. -/
  rowidsDistinct : LiteralData.rowidsDistinct (LiteralData.inserted table values) = true
  /-- The rowids of the table with the rows are signed 64-bit integers. -/
  rowidsBounded : (LiteralData.inserted table values).rows.all (fun row => LiteralData.boundedInteger row.rowid) = true

/-- The table after a fitting insert passes all four constraint checks.
Proof sketch: combine the four checks recorded by the insert condition. -/
theorem InsertFits.constraints {keys : List UniqueKey} {table : Table} {values : List (List Value)}
    (fits : InsertFits keys table values) :
    LiteralData.constraints keys (LiteralData.inserted table values) = true := by
  simp [LiteralData.constraints, fits.notNull, fits.typed, fits.checked, fits.keysDistinct]

end Belay.Sqlite.Model
