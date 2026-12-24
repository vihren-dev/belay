# Import a SQLite database

Use this optional Lake package to run a Belay program against existing
data. The reader opens the main database read-only. Running a migration
on the result changes only the model.

In a checkout, use the [example consumer](../../tests/native-import/lakefile.toml).
In another project, require the native package from a revision that
contains it. Replace `REVISION` with that commit. It also supplies
`import Belay`.

```toml
[[require]]
name = "belaySqliteNative"
git = "https://github.com/vihren-dev/belay"
rev = "REVISION"
subDir = "packages/belay-sqlite-native"

[[lean_exe]]
name = "inspect"
root = "Main"
```

Save this as `Main.lean` and run `lake update` and `lake exe inspect`.

```lean
import Belay
import Belay.Sqlite.Native

open Belay.Sqlite

def main : IO Unit := do
  let db ← Database.fromFile "app.sqlite"
  IO.println (repr (db.rows "users"))
```

Use `Database.fromBytes image` for a complete standalone SQLite image
in a Lean `ByteArray`. SQLite owns a private in-memory copy. An empty
array gives an empty database. A database in write-ahead logging mode
can have committed changes in a separate file. Use `fromFile` with the
original file and its sidecars in that case.

`Database.tryFromFile` and `Database.tryFromBytes` return
`IO (Except ImportError Database)`. Handle `invalid` for detected
damage, `unsupported` for schema or data outside the modeled subset
and `native` for operational errors such as a missing file.

## What import establishes

The reader uses one transaction and reads only stored data. It preserves
rowids and reads TEXT as UTF-8 bytes with an explicit length. It does
not replay inserts or fire application triggers. Use a UTF-8 database with
rowid tables and no columns that hide a rowid alias. Belay computes VIRTUAL
columns with the same expressions and affinities it uses for writes. If a
STORED value differs from the model's result, import returns `unsupported`.
For AUTOINCREMENT tables the reader preserves the stored marks and physical
rowids in `sqlite_sequence`, including marks above all surviving keys.
Use distinct owner names and nonnegative integer marks.
Schema definitions must be supported by the model. The importer does
not load extensions or restore connection settings.

The optional dependency pins leansqlite to the v4.36.0 sources. Its
SQLite 3.51.1 reader extracts compatible data for the SQLite 3.51.0
model. This assumes the reader agrees on stored values. Belay parses
schema SQL and evaluates subsequent statements with the model's profile.
An imported database carries the same validity proof as other public
databases. The proof does not establish that the reader extracted every
byte correctly or that a particular SQL history created the database.
Run the reader in isolation for untrusted input.
