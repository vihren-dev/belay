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

/-- The native fixture generator supplies independent SQLite input files. -/
def main (args : List String) : IO Unit := do
  let [good, bad] := args | throw (IO.userError "Supply the sample and invalid file paths.")
  sample good
  automaticKey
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
