import RebuildGuide

set_option doc.verso true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

/-! A fixture module of {lit}`tests/surface_rebuild_test.py`: the rebuilds of the guide with a read of the sessions
after them, with the outputs that the model gives, for a check against pinned SQLite (ADR 0017, S6, part 2). The four
runs are the rebuild in the right order, the wrong rebuild on a connection with foreign keys on, the right rebuild on
a database with a customer whose email is a blob, and the right rebuild on a database with a session of a customer
that does not exist. The copy cases exercise target write rules and implicit rowid allocation. -/

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
namespace RebuildReplays
open RebuildGuide

/-- A database of the guide's schema with a customer whose email is a blob. The copy into the rebuilt STRICT table
must refuse it. -/
def withBlob : Belay.Sqlite.Database := db! r"
  CREATE TABLE customers(id INTEGER PRIMARY KEY, name TEXT, email TEXT NOT NULL);
  CREATE TABLE sessions(id INTEGER PRIMARY KEY, customer_id INTEGER NOT NULL REFERENCES customers(id) ON DELETE CASCADE,
    expires_at INTEGER NOT NULL);
  INSERT INTO customers VALUES(1,'ada','Ada@X'),(2,'bob',X'4240');
  INSERT INTO sessions VALUES(10,1,100);"

/-- A database of the guide's schema with a session of customer 99, who does not exist. Foreign keys are off while
the database is built, so SQLite stores it. -/
def dangling : Belay.Sqlite.Database := db! r"
  CREATE TABLE customers(id INTEGER PRIMARY KEY, name TEXT, email TEXT NOT NULL);
  CREATE TABLE sessions(id INTEGER PRIMARY KEY, customer_id INTEGER NOT NULL REFERENCES customers(id) ON DELETE CASCADE,
    expires_at INTEGER NOT NULL);
  INSERT INTO customers VALUES(1,'ada','Ada@X');
  INSERT INTO sessions VALUES(10,1,100),(11,99,200);"

/-- The rebuild of the guide, and the read of the sessions. -/
def rightThenRead : Script := sql r"
  PRAGMA foreign_keys = OFF;
  BEGIN;
  CREATE TABLE customers_new (id INTEGER PRIMARY KEY, name TEXT, email TEXT NOT NULL) STRICT;
  INSERT INTO customers_new SELECT id, name, email FROM customers;
  DROP TABLE customers;
  ALTER TABLE customers_new RENAME TO customers;
  PRAGMA foreign_key_check;
  COMMIT;
  PRAGMA foreign_keys = ON;
  SELECT id, customer_id, expires_at FROM sessions ORDER BY id;"

/-- The wrong rebuild on a connection with foreign keys on, and the read of the sessions. -/
def wrongThenRead : Script := sql r"
  PRAGMA foreign_keys = ON;
  BEGIN;
  PRAGMA foreign_keys = OFF;
  CREATE TABLE customers_new (id INTEGER PRIMARY KEY, name TEXT, email TEXT NOT NULL) STRICT;
  INSERT INTO customers_new SELECT id, name, email FROM customers;
  DROP TABLE customers;
  ALTER TABLE customers_new RENAME TO customers;
  COMMIT;
  SELECT id, customer_id, expires_at FROM sessions ORDER BY id;"

/-- A source row with an integer primary key shared by each copy target. -/
def copySource : Belay.Sqlite.Database := db! r"
  CREATE TABLE src(id INTEGER PRIMARY KEY);
  INSERT INTO src VALUES(7);"

/-- A target trigger writes the copied key into a third table. -/
def copyWithAudit : Script := sql r"
  CREATE TABLE dst(id INTEGER PRIMARY KEY);
  CREATE TABLE audit(copied INTEGER);
  CREATE TRIGGER copied_key AFTER INSERT ON dst BEGIN
    INSERT INTO audit VALUES(NEW.id);
  END;
  INSERT INTO dst SELECT id FROM src;
  SELECT copied FROM audit;"

/-- Foreign-key enforcement rejects the copy because the parent table is empty. -/
def copyWithForeignKey : Script := sql r"
  PRAGMA foreign_keys = ON;
  CREATE TABLE parent(id INTEGER PRIMARY KEY);
  CREATE TABLE dst(id INTEGER PRIMARY KEY REFERENCES parent(id));
  INSERT INTO dst SELECT id FROM src;
  SELECT count(*) FROM dst;"

/-- Deleting the first source row leaves implicit rowids 2 and 3. The empty
target assigns 1 and 2 when it copies the remaining cell values. -/
def copyImplicit : Script := sql r"
  CREATE TABLE old(value INTEGER);
  INSERT INTO old VALUES(10),(20),(30);
  DELETE FROM old WHERE value = 10;
  CREATE TABLE fresh(value INTEGER);
  INSERT INTO fresh SELECT value FROM old;
  SELECT value FROM fresh ORDER BY value;"

open Lean Elab Meta in
/-- Keep exact model value tags so the test can compare native observations. Show each ranked
result as its sample ({name}`sampleRows`): the groups in order, each group as its sample. -/
def outputJson : Output → Json
  | .rows result => Json.mkObj [("rows", toJson (sampleRows result))]
  | .done changes => Json.mkObj [("done", toJson changes)]
  | .error code => Json.mkObj [("error", toJson code)]
  | .oneOf results => Json.mkObj [("oneOf", toJson (results.map sampleRows))]
  | .unmodeled reason => Json.mkObj [("unmodeled", toJson reason)]
  | .permitted result => Json.mkObj [("permitted", toJson (sampleRows result))]

open Lean Elab Meta in
/-- Emit one replay: the SQL text, and the outputs that the model gives. -/
def emitReplay (name : String) (report : Replay.Report) : Term.TermElabM Unit := do
  logInfo m!"REPLAY:{(Json.mkObj [("name", toJson name), ("sql", toJson report.sqlite),
    ("outputs", toJson (report.outputs.map outputJson))]).compress}"

open Lean Elab Meta in
/-- Replay each script on the database it runs on. -/
elab "report_rebuild_replays" : command => Command.liftTermElabM do
  emitReplay "right" (← Replay.scriptReport (mkConst ``sample) (mkConst ``rightThenRead))
  emitReplay "wrong-enforced" (← Replay.scriptReport (mkConst ``sample) (mkConst ``wrongThenRead))
  emitReplay "with-blob" (← Replay.scriptReport (mkConst ``withBlob) (mkConst ``rightThenRead))
  emitReplay "dangling" (← Replay.scriptReport (mkConst ``dangling) (mkConst ``rightThenRead))
  emitReplay "copy-audit" (← Replay.scriptReport (mkConst ``copySource) (mkConst ``copyWithAudit))
  emitReplay "copy-foreign-key" (← Replay.scriptReport (mkConst ``copySource) (mkConst ``copyWithForeignKey))
  emitReplay "copy-implicit" (← Replay.scriptReport (mkConst ``copySource) (mkConst ``copyImplicit))

report_rebuild_replays

end RebuildReplays
