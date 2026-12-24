import Belay
import Belay.Sqlite.Native

set_option doc.verso true

/-! Use only a downstream Lean executable to check the optional public import API. -/

open Belay.Sqlite

/-- Both APIs must preserve the same rows, including bytes after a zero and hidden rowids. -/
private def sample (path : System.FilePath) : IO Unit := do
  let image ← IO.FS.readBinFile path
  let db ← Database.fromFile path
  let copy ← Database.fromBytes image
  unless decide (db = copy) && (← IO.FS.readBinFile path) == image do
    throw (IO.userError "File and memory imports differ or the source changed.")
  unless db.rows "t" == some [
      [.integer (-5), .text [97, 0, 98], .blob [0, 255], .real (1.25 : Float).toBits, .null],
      [.integer 41, .text [128, 255], .blob [], .real (-2.5 : Float).toBits, .integer 7]] &&
      db.rows "other" == some [[.integer 1, .integer 2, .integer 3]] &&
      (db.raw.rowsAt 1).map (·.rowid) == [73] &&
      db.catalog.map (·.name.text) == ["t", "other", "other_key", "labels"] do
    throw (IO.userError "Check physical keys, storage classes and catalog order.")

/-- Check rejection after a plausible SQLite header. A reader must not silently return an empty database. -/
private def malformed (path : System.FilePath) : IO Unit := do
  let .error (.invalid _) ← Database.tryFromFile path
    | throw (IO.userError "Expected an invalid file.")
  let .error (.invalid _) ← Database.tryFromBytes (← IO.FS.readBinFile path)
    | throw (IO.userError "Expected an invalid image.")

/-- The empty owner table cannot tell the reader that 44 was already allocated. -/
private def automaticKey : IO Unit := do
  let db ← Database.fromBytes (← IO.FS.readBinFile "sequence.sqlite")
  unless (db.raw.rowsAt 0).map (·.rowid) == [2] do
    throw (IO.userError "Expected the surviving sequence entry to retain rowid 2.")
  let script := sql r"
    SELECT seq FROM sqlite_sequence WHERE name='t';
    INSERT INTO t DEFAULT VALUES RETURNING id;"
  let result := script.runOn (db.raw.connection Belay.Sqlite.Model.Counters.newConnection)
  unless result.outputs == [Output.bag [[44]], Output.bag [[45]]] do
    throw (IO.userError "Expected the stored mark 44 and the new key 45.")

/-- Import must preserve the default's spelling and defer its UTC value to each INSERT.
Explicit values require no clock. ADD COLUMN must still refuse this default on a populated table. -/
private def clockDefault : IO Unit := do
  let db ← Database.fromFile "clock.sqlite"
  let some flagsTable := db.raw.catalog.tableAt 1
    | throw (IO.userError "Expected the imported flags table.")
  unless flagsTable.columns.map (·.clockDefault) == [false] &&
      flagsTable.columns.map (·.nonConstantDefault) == [true] do
    throw (IO.userError "A negated boolean needs an empty table for ADD COLUMN but no clock.")
  let some ddl := Replay.databaseSql db
    | throw (IO.userError "Expected Replay.databaseSql to render the imported table.")
  let .ok statements ← Replay.translated ddl
    | throw (IO.userError s!"Check parentheses and the trailing line comment in {ddl}")
  unless statements.size == 2 do
    throw (IO.userError s!"Expected two CREATE TABLE statements in {ddl}")
  let flags := db.run (sql r"
    SELECT dflt_value FROM pragma_table_info('flags');
    INSERT INTO flags DEFAULT VALUES RETURNING v;
    INSERT INTO flags VALUES(NULL), ('manual') RETURNING v;")
  unless flags.outputs == [Output.bag [["NoT false"]], Output.bag [["1"]], Output.bag [[.null], ["manual"]]] do
    throw (IO.userError "Check imported boolean default spelling, text affinity and explicit values.")
  let explicit := db.run (sql r"
    SELECT dflt_value FROM pragma_table_info('stamps');
    INSERT INTO stamps VALUES(NULL), ('manual') RETURNING stamp;")
  unless explicit.outputs == [Output.bag [["datetime('now') -- UTC"]], Output.bag [[.null], ["manual"]]] do
    throw (IO.userError "Check imported default spelling and explicit values without a clock.")
  let add := sql r"ALTER TABLE stamps ADD COLUMN added DEFAULT (datetime('now'))"
  unless (db.run add).outputs == [.done 0] && (explicit.db.run add).outputs == [.error 1] do
    throw (IO.userError "Expected the clock default to prevent ADD COLUMN only when rows exist.")
  let insert := sql r"INSERT INTO stamps DEFAULT VALUES RETURNING stamp"
  unless (db.run insert).outputs == [.unmodeled clockUnmodeled] do
    throw (IO.userError "Expected the omitted timestamp to require a clock.")
  let before := db.run insert (clockAt "2024-12-31 23:59:59.999")
  let after := before.db.run insert (clockAt "2025-01-01 00:00:00")
  unless before.outputs == [Output.bag [["2024-12-31 23:59:59"]]] &&
      after.outputs == [Output.bag [["2025-01-01 00:00:00"]]] do
    throw (IO.userError "Expected each omitted timestamp to use its own INSERT clock.")

/-- Check that imported expression defaults survive schema replay. Each omitted cell
uses the INSERT clock before column affinity. Explicit cells bypass the expressions. -/
private def scalarDefaults : IO Unit := do
  let db ← Database.fromFile "scalar.sqlite"
  let some ddl := Replay.databaseSql db | throw (IO.userError "Expected the scalar table.")
  let .ok _ ← Replay.translated ddl | throw (IO.userError s!"Check scalar defaults in {ddl}")
  let explicit := db.run (sql r"INSERT INTO s VALUES(1,NULL,7,'manual','utc') RETURNING *")
  unless explicit.outputs == [Output.bag [[1, .null, 7, "manual", "utc"]]] do
    throw (IO.userError "An explicit cell used a clock default.")
  let insert := sql r"INSERT INTO s(id) VALUES(2),(3) RETURNING seconds,millis,stamp,local"
  let row : List Value := [1735689600, 1735689600000, "2025-01-01 00:00:00.123", "2025-01-01 00:00:00"]
  unless (db.run insert (clockAt "2025-01-01 00:00:00.123")).outputs == [Output.bag [row, row]] do
    throw (IO.userError "Check imported UTC expressions, storage classes and the shared INSERT clock.")
  let add := sql r"ALTER TABLE s ADD COLUMN n DEFAULT (3600*12)"
  unless (db.run add).outputs == [.done 0] && (explicit.db.run add).outputs == [.error 1] do
    throw (IO.userError "Arithmetic ADD COLUMN requires an empty table.")

/-- Forward references cross a STORED cell and a virtual cell. The key and the
quoted base column must keep their positions when the model fills the virtual cells. -/
private def generatedColumns : IO Unit := do
  let db ← Database.fromFile "generated.sqlite"
  let copy ← Database.fromBytes (← IO.FS.readBinFile "generated.sqlite")
  let expected : List (List Value) :=
    [["13", 17, 12, 6, 5, "14"], [.null, 21, .null, .null, .null, .null]]
  unless decide (db = copy) && db.rows "t" == some expected do
    throw (IO.userError "Check generated values, NULLs and affinities after import.")
  let changed := db.run (sql r#"UPDATE t SET "select"=6 WHERE id=17 RETURNING *"#)
  unless changed.outputs == [Output.bag [["15", 17, 14, 7, 6, "16"]]] do
    throw (IO.userError "Check generated dependencies after updating an imported row.")
  let .error (.unsupported _) ← Database.tryFromFile "stale.sqlite"
    | throw (IO.userError "Expected refusal of a stale STORED cell.")

/-- The native fixture generator supplies independent SQLite input files. -/
def main (args : List String) : IO Unit := do
  let [good, bad] := args | throw (IO.userError "Supply the sample and invalid file paths.")
  sample good
  automaticKey
  clockDefault
  scalarDefaults
  generatedColumns
  malformed bad
  for path in ["missing.sqlite", "", ":memory:"] do
    let .error (.native _) ← Database.tryFromFile path
      | throw (IO.userError s!"Expected a file access failure for {path}.")
  let .error (.invalid _) ← Database.tryFromBytes "bad".toUTF8
    | throw (IO.userError "Expected an invalid file header.")
  unless decide ((← Database.fromBytes ByteArray.empty) = Database.empty) do
    throw (IO.userError "Expected an empty database.")
  let image ← IO.FS.readBinFile good
  let .error (.unsupported _) ← Database.tryFromBytes (image.set! 18 2)
    | throw (IO.userError "Expected refusal of a standalone WAL image.")
  for file in ["utf16.sqlite", "unsupported.sqlite", "negative.sqlite"] do
    let .error (.unsupported _) ← Database.tryFromFile file
      | throw (IO.userError s!"Expected refusal of {file}.")
