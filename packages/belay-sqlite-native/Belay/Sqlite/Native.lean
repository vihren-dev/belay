import Belay.Sqlite.Native.Rows

set_option doc.verso true

/-! File and memory entry points for the optional SQLite reader. -/

namespace Belay.Sqlite.Database

/-- The C bridge transfers one private copy to SQLite, which releases it when the connection closes. -/
@[extern "belay_load_image"] private opaque loadImage
    (connection : @& SQLite.FFI.Conn) (image : @& ByteArray) : IO UInt32

/-- SQLite reports NOTADB and CORRUPT on the first read, which may follow a successful open. -/
private def report (err : IO.Error) : ImportError :=
  match err with
  | .otherError code reason =>
    match code % 256 with
    | 11 | 26 => .invalid s!"{reason}. Check that the image contains a complete SQLite database."
    | 1 => .unsupported s!"{reason}. Check the schema, collations and required extensions."
    | _ => .native s!"{err}. Check access to the database and available resources."
  | _ => .native s!"{err}. Check access to the database and available resources."

/-- Hold one read transaction through catalog inspection and all table scans.
The connection belongs to this import. Closing it releases the read lock on every exit. -/
private def read (db : SQLite) : IO (Except ImportError Database) := do
  db.exec "PRAGMA trusted_schema=OFF; PRAGMA query_only=ON; BEGIN"
  let result ← Native.database db |>.run
  db.exec "ROLLBACK"
  return result

/-- Read the main database from an existing file in one read transaction. Use
{lean}`tryFromFile "example.sqlite"` to handle unsupported schemas separately.
The result certifies model validity. It does not certify the input's history. -/
def tryFromFile (path : System.FilePath) : IO (Except ImportError Database) := do
  if path.toString.isEmpty || path.toString == ":memory:" || path.toString.contains '\x00' then
    return .error (.native "Supply the path of an existing SQLite file.")
  try
    read (← SQLite.openWith path .readonly)
  catch err => return .error (report err)

/-- Read a complete standalone main database image in memory. An empty image gives
the empty database. Use {name}`tryFromFile` for a live database with a write-ahead log. -/
def tryFromBytes (image : ByteArray) : IO (Except ImportError Database) := do
  if image.isEmpty then return .ok Database.empty
  unless image.size >= 100 && image.extract 0 16 == "SQLite format 3\x00".toUTF8 do
    return .error (.invalid "Supply a complete SQLite image with its file header.")
  if image[18]! == 2 || image[19]! == 2 then
    return .error (.unsupported "A WAL image can omit committed pages. Open the live database with tryFromFile.")
  try
    let db ← SQLite.open ":memory:"
    let rc ← loadImage db.connection image
    unless rc == 0 do
      return .error (.native s!"Cannot load the image. Check SQLite error {rc} and available memory.")
    read db
  catch err => return .error (report err)

/-- Read a database, for example {lean}`fromFile "app.sqlite"`. Import does not run the
application's inserts, defaults or triggers. Use {name}`tryFromFile` for structured errors. -/
def fromFile (path : System.FilePath) : IO Database := do
  IO.ofExcept ((← tryFromFile path).mapError fun e => IO.userError (toString e))

/-- Read SQLite bytes in memory, for example {lean}`fromBytes ByteArray.empty`.
Use {name}`tryFromBytes` for structured errors. -/
def fromBytes (image : ByteArray) : IO Database := do
  IO.ofExcept ((← tryFromBytes image).mapError fun e => IO.userError (toString e))

end Belay.Sqlite.Database
