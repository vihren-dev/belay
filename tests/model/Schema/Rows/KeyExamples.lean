import Belay.Sqlite.Model
import Values.Scalar.KeyExamples

set_option doc.verso true

/-! Examples of unique key equality (ADR 0012, amendment 4; slice 5a), checked by
{lit}`#guard`: SQLite's comparison of stored cells with the BINARY collation, NULL,
composite keys, and the uniqueness check of a table. -/

namespace Belay.Sqlite.Model.KeyExamples
open Belay.Sqlite.Model LiteralData

/-! An integer already has its stored form under INTEGER affinity.
{assert}`storedForm .integer (.integer 5) = true`.
An empty key has no term on which the rows could differ.
{assert}`keyEqual { terms := [] } { rowid := 0, values := [] } { rowid := 1, values := [] } = true`. -/

/-! The default collation compares identical text as equal.
{assert}`keyCellsEqual (.text [97]) (.text [97]) = true`. -/

-- Numbers by value, TEXT and BLOB by bytes, different storage classes never, NULL never.
#guard keyCellsEqual (.integer 1) realOne
#guard keyCellsEqual (.text [97]) (.text [97])
#guard !keyCellsEqual (.text [97]) (.text [65])
#guard !keyCellsEqual (.integer 1) (.text [49])
#guard !keyCellsEqual (.text [49]) (.blob [49])
#guard !keyCellsEqual .null .null

/-- A row of two cells. -/
def row (rowid : Int) (first second : Value) : Row := { rowid, values := [first, second] }

-- A composite key conflicts only when every cell conflicts; a NULL cell never does.
#guard keyEqual (.ofColumns [] [0, 1]) (row 1 (.integer 1) (.text [120])) (row 2 realOne (.text [120]))
#guard !keyEqual (.ofColumns [] [0, 1]) (row 1 (.integer 1) (.text [120])) (row 2 (.integer 1) (.text [121]))
#guard !keyEqual (.ofColumns [] [0, 1]) (row 1 (.integer 1) .null) (row 2 (.integer 1) .null)
-- The uniqueness check of a table over its rows.
#guard uniqueRows (.ofColumns [] [0]) [row 1 (.text [97]) .null, row 2 (.text [65]) .null]
#guard !uniqueRows (.ofColumns [] [0]) [row 1 (.integer 1) .null, row 2 realOne .null]
#guard uniqueRows (.ofColumns [] [0]) [row 1 (.integer 1) .null, row 2 (.text [49]) .null]

end Belay.Sqlite.Model.KeyExamples
