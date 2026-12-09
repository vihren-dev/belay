import Belay

set_option sql.check false
set_option doc.verso true

/-! Compare fixed and varying reads in INSERT, UPDATE and DELETE. Each pair checks
whether the raw write path changes the target and reports the change count. -/

namespace ExpressionWriteCases

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- Two rows tie at the start of the inner ordering. The target starts with one row. -/
private def db : Database := db! r"CREATE TABLE t(g INTEGER,v INTEGER);
  INSERT INTO t VALUES (1,9),(1,3),(2,5),(2,4);
  CREATE TABLE w(z INTEGER); INSERT INTO w VALUES(1);"

/-- Check the public ending of the write and read the target on its final connection. -/
private def outcome (script : Script) : Bool × Option Output × List Output :=
  let run := db.raw.run script
  let out := run.outputs.head?
  (out.any (· matches .unmodeled _) && run.connection.state.database == db.raw, out,
    ((sql "SELECT z FROM w ORDER BY z").runOn run.connection).outputs)

/-- A refused write ends the script with the original target row. -/
private def refused (script : Script) : Bool :=
  let (stopped, _, rows) := outcome script
  stopped && rows == [Output.ordered [[.integer 1]]]

/-- A successful write reports its change count and leaves the expected target rows. -/
private def writeMatches (script : Script) (count : Nat) (values : List Int) : Bool :=
  let (_, out, rows) := outcome script
  out == some (.done count) && rows == [Output.ordered (values.map fun v => [.integer v])]

/-- INSERT SELECT checks the raw source production. A tied scalar stops the write.
The fixed scalar appends 9. -/
example : refused (sql "INSERT INTO w SELECT (SELECT v FROM t ORDER BY g)") ∧
    writeMatches (sql "INSERT INTO w SELECT (SELECT v FROM t WHERE v=9)") 1 [1,9] := by
  decide +kernel

/-- INSERT VALUES checks the expression cell. Its raw scalar must be certain. -/
example : refused (sql "INSERT INTO w VALUES((SELECT v FROM t ORDER BY g))") ∧
    writeMatches (sql "INSERT INTO w VALUES((SELECT v FROM t WHERE v=9))") 1 [1,9] := by
  decide +kernel

/-- UPDATE checks the scalar on selected rows. A false filter skips the assignment. -/
example : refused (sql "UPDATE w SET z=(SELECT v FROM t ORDER BY g)") ∧
    writeMatches (sql "UPDATE w SET z=(SELECT v FROM t WHERE v=9)") 1 [9] ∧
    writeMatches (sql "UPDATE w SET z=(SELECT v FROM t ORDER BY g) WHERE 0") 0 [1] := by
  decide +kernel

/-- DELETE checks membership on its raw window. The fixed window excludes the target. -/
example : refused (sql "DELETE FROM w WHERE z IN (SELECT v FROM t ORDER BY g LIMIT 1)") ∧
    writeMatches (sql "DELETE FROM w WHERE z IN (SELECT v FROM t WHERE v=9)") 0 [1] := by
  decide +kernel

/-- INSERT SELECT requires both columns of the derived row to be certain. -/
example : refused (sql "INSERT INTO w SELECT x FROM
    (SELECT 1 AS x,v AS y FROM t ORDER BY g LIMIT 1)") := by
  decide +kernel

end ExpressionWriteCases
