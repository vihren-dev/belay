import InsertSelectExamples

set_option doc.verso true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

/-! A fixture module of {lit}`tests/surface_schema_script_test.py`: scripts of the statements that the schema step laws
describe (ADR 0017, S6, task {lit}`20261027-schema-script-laws`), with the outputs that the model gives, for a check
against pinned SQLite. The scripts drop the parent of a foreign key with enforcement off and on, run the failing
CREATE TABLE, DROP TABLE, COMMIT and BEGIN, turn the enforcement on inside and outside a transaction, and run the
INSERT from a query that succeeds and the four that fail. The literal INSERT cases include two equal keys in one batch. -/

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SchemaStepLaws InsertSelectExamples
namespace SchemaScriptReplays

/-- DROP TABLE of the parent with enforcement off, then a read of the child. The child keeps its three rows. -/
def dropOff : Script := sql r"DROP TABLE p; SELECT id, pid, note FROM c ORDER BY id;"

/-- DROP TABLE of the parent with enforcement on, then a read of the child. The cascade removes its rows. -/
def dropOn : Script := sql r"PRAGMA foreign_keys = ON; DROP TABLE p; SELECT id, pid, note FROM c ORDER BY id;"

/-- The failing CREATE TABLE and DROP TABLE, and the transaction statements out of order, then the settings. -/
def refusals : Script := sql r"
  CREATE TABLE p(id INTEGER);
  DROP TABLE zz;
  COMMIT;
  BEGIN;
  BEGIN;
  PRAGMA foreign_keys = ON;
  PRAGMA foreign_keys;
  COMMIT;
  PRAGMA foreign_keys = ON;
  PRAGMA foreign_keys;
  PRAGMA foreign_key_check;
  SELECT count(*) FROM c;"

/-- The INSERT from a query that succeeds, the four that fail, and a read of the target. -/
def inserts : Script := sql r"
  INSERT INTO dst SELECT id, name FROM src;
  INSERT INTO dst SELECT id, name FROM holes;
  INSERT INTO dstUnique SELECT id, name FROM src;
  INSERT INTO dstChecked SELECT id, name FROM src;
  INSERT INTO dstStrict SELECT id, name FROM src;
  SELECT id, name FROM dst ORDER BY id;"

/-- A duplicate within one INSERT fails on an empty destination. The next INSERT stores both rows. -/
def literalInserts : Script := sql r"
  INSERT INTO dst VALUES (1,'a'), (1,'b');
  INSERT INTO dst VALUES (1,'a'), (2,'b');
  SELECT id, name FROM dst ORDER BY id;
  INSERT INTO dstUnique VALUES (NULL,'b'), (12,NULL);
  INSERT INTO dstUnique VALUES (13,'a');
  CREATE UNIQUE INDEX foldedDstName ON dstUnique(name COLLATE NOCASE);
  INSERT INTO dstUnique VALUES (13,'c'), (14,'C');
  SELECT id, name FROM dstUnique ORDER BY id;"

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
/-- Emit one replay of the S5 path: the SQL text, and the outputs that the model gives. -/
def emitReplay (name : String) (report : Replay.Report) : Term.TermElabM Unit := do
  logInfo m!"REPLAY:{(Json.mkObj [("name", toJson name), ("sql", toJson report.sqlite),
    ("outputs", toJson (report.outputs.map outputJson))]).compress}"

open Lean Elab Meta in
/-- Replay each script on the database it runs on. -/
elab "report_schema_replays" : command => Command.liftTermElabM do
  emitReplay "drop-off" (← Replay.scriptReport (mkConst ``family) (mkConst ``dropOff))
  emitReplay "drop-on" (← Replay.scriptReport (mkConst ``family) (mkConst ``dropOn))
  emitReplay "refusals" (← Replay.scriptReport (mkConst ``family) (mkConst ``refusals))
  emitReplay "literals" (← Replay.scriptReport (mkConst ``warehouse) (mkConst ``literalInserts))
  emitReplay "inserts" (← Replay.scriptReport (mkConst ``warehouse) (mkConst ``inserts))

report_schema_replays

end SchemaScriptReplays
