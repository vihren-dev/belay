module
import all SQLite.LowLevel
public import SQLite.LowLevel

set_option doc.verso true

/-! Access the statement handle only in the bridge that preserves embedded zero bytes. -/

namespace Belay.Sqlite.Native

/-- Request UTF-8 bytes with the length from the same statement. -/
@[extern "belay_text_bytes"] private opaque readText (stmt : @& SQLite.FFI.Stmt)
    (column : Int32) : IO ByteArray

/-- Preserve all bytes of a TEXT cell, including embedded zeros. For example, column
zero in {lit}`SELECT char(0)` gives one byte. Call only for TEXT. -/
public def textBytes (stmt : SQLite.Stmt) (column : Int32) : IO ByteArray :=
  readText stmt.stmt column

end Belay.Sqlite.Native
