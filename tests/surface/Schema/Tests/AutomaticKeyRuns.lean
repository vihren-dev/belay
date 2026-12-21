import Belay

set_option doc.verso true
set_option sql.orderWarnings false

/-! Exercise the grammar, resolution and execution of automatic keys through
{name}`Belay.Sqlite.Script.runOn`. Each check compares every statement output
with the expected SQLite 3.51.0 response. Use bags for unordered results. -/

namespace AutomaticKeyRuns
open Belay.Sqlite

/-- Start each script on an empty database with known zero counters. -/
private def outputs (script : Script) : List Output :=
  (script.runOn (Database.empty.raw.connection Belay.Sqlite.Model.Counters.newConnection)).outputs

-- The two catalog names show only tables. The sequence starts empty.
-- User attempts to create, index and drop the internal table fail.
#guard outputs (sql r"
  SELECT name FROM sqlite_master WHERE type='table';
  SELECT * FROM sqlite_sequence;
  CREATE TABLE sqlite_sequence(name,seq);
  CREATE TABLE t(id INTEGER PRIMARY KEY AUTOINCREMENT, x);
  CREATE INDEX by_x ON t(x);
  SELECT name FROM sqlite_schema WHERE type='table';
  SELECT * FROM sqlite_sequence;
  CREATE INDEX by_name ON sqlite_sequence(name);
  DROP TABLE sqlite_sequence;
  SELECT * FROM sqlite_sequence;") =
  [.rows [], .error 1, .error 1, .done 0, .done 0, Output.bag [["t"], ["sqlite_sequence"]],
   .rows [], .error 1, .error 1, .rows []]

-- Only a rowid alias can use AUTOINCREMENT. DESC on a table constraint
-- keeps the alias. IF NOT EXISTS skips the invalid replacement definition.
#guard outputs (sql r"
  CREATE TABLE bad(id INT PRIMARY KEY AUTOINCREMENT);
  CREATE TABLE bad(id INTEGER PRIMARY KEY DESC AUTOINCREMENT);
  CREATE TABLE bad(id INTEGER, x, PRIMARY KEY(id,x AUTOINCREMENT));
  CREATE TABLE bad(id INTEGER PRIMARY KEY AUTOINCREMENT) WITHOUT ROWID;
  SELECT name FROM sqlite_master WHERE type='table';
  CREATE TABLE t(id INTEGER, PRIMARY KEY(id DESC AUTOINCREMENT));
  CREATE TABLE IF NOT EXISTS t(id INT PRIMARY KEY AUTOINCREMENT);
  INSERT INTO t DEFAULT VALUES;
  SELECT * FROM sqlite_sequence;") =
  [.error 1, .error 1, .error 1, .error 1, .rows [], .done 0, .done 0, .done 1, Output.bag [["t", 1]]]

-- The same deletion permits reuse on the ordinary path. Internal writes
-- leave the user change counts and last insert rowid alone.
#guard outputs (sql r"
  CREATE TABLE a(id INTEGER PRIMARY KEY);
  CREATE TABLE b(id INTEGER PRIMARY KEY AUTOINCREMENT);
  INSERT INTO a VALUES(44);
  INSERT INTO b VALUES(44);
  DELETE FROM a;
  DELETE FROM b;
  SELECT seq FROM sqlite_sequence WHERE name='b';
  INSERT INTO a DEFAULT VALUES RETURNING id;
  BEGIN;
  INSERT INTO b DEFAULT VALUES RETURNING id;
  ROLLBACK;
  INSERT INTO b VALUES(NULL) RETURNING id;
  SELECT changes(), total_changes(), last_insert_rowid();") =
  [.done 0, .done 0, .done 1, .done 1, .done 1, .done 1, Output.bag [[44]], Output.bag [[1]],
   .done 0, Output.bag [[45]], .done 0, Output.bag [[45]], Output.bag [[1, 7, 45]]]

-- INSERT SELECT creates a zero entry on an empty input. Each table keeps
-- its own mark through rename and drop, even when the first owner goes away.
#guard outputs (sql r"
  CREATE TABLE a(id INTEGER PRIMARY KEY AUTOINCREMENT);
  CREATE TABLE b(id INTEGER PRIMARY KEY AUTOINCREMENT);
  INSERT INTO b SELECT id FROM a;
  SELECT * FROM sqlite_sequence;
  INSERT INTO a VALUES(10),(NULL),(2);
  INSERT INTO b SELECT id FROM a;
  ALTER TABLE b RENAME TO c;
  SELECT * FROM sqlite_sequence;
  DROP TABLE a;
  DELETE FROM c;
  INSERT INTO c DEFAULT VALUES RETURNING id;
  DROP TABLE c;
  SELECT * FROM sqlite_sequence;
  CREATE TABLE c(id INTEGER PRIMARY KEY AUTOINCREMENT);
  INSERT INTO c DEFAULT VALUES RETURNING id;") =
  [.done 0, .done 0, .done 0, Output.bag [["b", 0]], .done 3, .done 3, .done 0,
   Output.bag [["a", 11], ["c", 11]], .done 0, .done 3, Output.bag [[12]], .done 0,
   .rows [], .done 0, Output.bag [[1]]]

-- A reference to the keyless sequence table cannot find a parent key.
-- The mismatched reference leaves the internal ownership edits available.
#guard outputs (sql r"
  CREATE TABLE a(id INTEGER PRIMARY KEY AUTOINCREMENT);
  INSERT INTO a DEFAULT VALUES;
  CREATE TABLE c(x REFERENCES sqlite_sequence(name));
  ALTER TABLE a RENAME TO b;
  SELECT * FROM sqlite_sequence;
  DROP TABLE b;
  SELECT * FROM sqlite_sequence;") =
  [.done 0, .done 1, .done 0, .done 0, Output.bag [["b", 1]], .done 0, .rows []]

-- UPDATE can move a live key above the mark. The next allocation depends
-- on whether that row is still present.
#guard outputs (sql r"
  CREATE TABLE t(id INTEGER PRIMARY KEY AUTOINCREMENT);
  INSERT INTO t DEFAULT VALUES;
  UPDATE t SET id=99;
  SELECT seq FROM sqlite_sequence;
  DELETE FROM t;
  INSERT INTO t DEFAULT VALUES RETURNING id;
  UPDATE t SET id=99;
  INSERT INTO t DEFAULT VALUES RETURNING id;") =
  [.done 0, .done 1, .done 1, Output.bag [[1]], .done 1, Output.bag [[2]], .done 1, Output.bag [[100]]]

/-- Seed one row for conflicts on a column other than the automatic key. -/
private def seed : Script := sql r"
  CREATE TABLE t(id INTEGER PRIMARY KEY AUTOINCREMENT, x UNIQUE);
  INSERT INTO t(x) VALUES('A');"

-- IGNORE consumes the candidate even when no row was written.
#guard outputs (seed ++ sql r"
  INSERT OR IGNORE INTO t(x) VALUES('A'),('B') RETURNING id;
  INSERT OR IGNORE INTO t VALUES(44,'A');
  SELECT seq FROM sqlite_sequence;
  SELECT changes(), total_changes(), last_insert_rowid();") =
  [.done 0, .done 1, Output.bag [[3]], .done 0, Output.bag [[44]], Output.bag [[0, 2, 3]]]

-- FAIL keeps the first row without publishing the new mark.
#guard outputs (seed ++ sql r"
  INSERT OR FAIL INTO t(x) VALUES('B'),('A');
  SELECT id FROM t;
  SELECT seq FROM sqlite_sequence;
  SELECT changes(), total_changes(), last_insert_rowid();") =
  [.done 0, .done 1, .error 19, Output.bag [[1], [2]], Output.bag [[1]], Output.bag [[1, 2, 2]]]

-- ABORT removes that row and preserves last_insert_rowid().
#guard outputs (seed ++ sql r"
  INSERT OR ABORT INTO t(x) VALUES('B'),('A');
  SELECT id FROM t;
  SELECT seq FROM sqlite_sequence;
  SELECT changes(), total_changes(), last_insert_rowid();") =
  [.done 0, .done 1, .error 19, Output.bag [[1]], Output.bag [[1]], Output.bag [[0, 1, 2]]]

-- ROLLBACK also removes the mark published by the preceding statement.
#guard outputs (seed ++ sql r"
  BEGIN;
  INSERT INTO t VALUES(44,'B');
  INSERT OR ROLLBACK INTO t(x) VALUES('A');
  COMMIT;
  INSERT INTO t DEFAULT VALUES RETURNING id;") =
  [.done 0, .done 1, .done 0, .done 1, .error 19, .error 1, Output.bag [[2]]]

-- An exhausted mark still permits a free explicit key.
#guard outputs (seed ++ sql r"
  INSERT INTO t(id) VALUES(9223372036854775807);
  DELETE FROM t;
  INSERT INTO t DEFAULT VALUES;
  INSERT INTO t(id) VALUES(9) RETURNING id;
  SELECT seq FROM sqlite_sequence;") =
  [.done 0, .done 1, .done 1, .done 2, .error 13, Output.bag [[9]], Output.bag [[9223372036854775807]]]

-- SQLITE_FULL rolls back the transaction. COMMIT then finds no transaction.
#guard outputs (seed ++ sql r"
  BEGIN;
  INSERT INTO t(id) VALUES(9223372036854775807);
  DELETE FROM t;
  INSERT INTO t DEFAULT VALUES;
  COMMIT;
  SELECT id FROM t;
  SELECT seq FROM sqlite_sequence;
  INSERT INTO t DEFAULT VALUES RETURNING id;") =
  [.done 0, .done 1, .done 0, .done 1, .done 2, .error 13, .error 1, Output.bag [[1]], Output.bag [[1]], Output.bag [[2]]]

/-- A boundary case must reach the requested statement before declining it. -/
private def declined (statement : Script) : Bool :=
  match outputs (seed ++ statement) with
  | [.done 0, .done 1, .unmodeled _] => true
  | _ => false

-- These cases need semantics beyond ordinary sequence maintenance.
#guard declined (sql r"UPDATE sqlite_sequence SET seq=1234 WHERE name='t'")
#guard declined (sql r"INSERT INTO t(x) VALUES('A') ON CONFLICT(x) DO UPDATE SET id=999")
#guard declined (sql r"SELECT rootpage FROM sqlite_master WHERE type='table'")

end AutomaticKeyRuns
