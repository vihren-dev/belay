import Belay
import BelaySqlite.Exec
import SqliteMigration.Interaction

set_option doc.verso true

/-! Compare the schema and write engine against the reference on the
{lit}`p6/writes` harness scripts. Check the full connection on every
returned step. Continue after SQL errors and stop only at a support gap.
The recorded traces retain every counter and the transaction flag. -/

namespace WriteComparison
open Belay.Sqlite Belay.Sqlite.Model BelayFoundations.Exec

set_option sql.orderWarnings false in
/-- Check the complete alter through view scripts. -/
private def group0 : List (String × Script) := [
  ("alter", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER UNIQUE);
    INSERT INTO t VALUES(1,10),(2,20);
    ALTER TABLE t ADD COLUMN y INTEGER NOT NULL DEFAULT 7; ALTER TABLE t RENAME TO u;
    SELECT id,x,y FROM u ORDER BY id; CREATE INDEX ux ON u(x); DROP INDEX ux; DROP TABLE u;
    DROP TABLE IF EXISTS u"),
  ("backfill", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER UNIQUE);
    INSERT INTO t VALUES(1,10),(2,20); ALTER TABLE t ADD COLUMN z INTEGER AS (x+1);
    SELECT id,z FROM t ORDER BY id; ALTER TABLE t ADD COLUMN y INTEGER NOT NULL;
    SELECT id,x FROM t ORDER BY id"),
  ("index", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER); INSERT INTO t VALUES(1,9),(2,9);
    CREATE UNIQUE INDEX ux ON t(x); INSERT INTO t VALUES(3,9);
    SELECT id,x FROM t ORDER BY id"),
  ("view", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER UNIQUE);
    INSERT INTO t VALUES(1,10),(2,20); CREATE VIEW visible AS SELECT x FROM t WHERE id=2;
    SELECT x FROM visible; DROP VIEW visible; SELECT x FROM visible")]

set_option sql.orderWarnings false in
/-- Check the complete rename through without-rowid scripts. -/
private def group1 : List (String × Script) := [
  ("rename", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER UNIQUE);
    INSERT INTO t VALUES(1,10),(2,20); ALTER TABLE t RENAME COLUMN x TO y;
    SELECT id,y FROM t ORDER BY id"),
  ("update", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER UNIQUE);
    INSERT INTO t VALUES(1,10),(2,20); UPDATE t SET x=x+1 WHERE id=1 RETURNING id,x;
    DELETE FROM t WHERE id=2 RETURNING x; SELECT id,x FROM t ORDER BY id"),
  ("strict", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER CHECK (x>0)) STRICT;
    INSERT INTO t VALUES(1,'13') RETURNING x; INSERT INTO t VALUES(2,'oops');
    INSERT INTO t VALUES(3,0); SELECT id,x FROM t ORDER BY id"),
  ("without-rowid", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER) WITHOUT ROWID;
    INSERT INTO t VALUES(1,10),(2,20); DELETE FROM t WHERE x=10;
    SELECT id,x FROM t ORDER BY id")]

set_option sql.orderWarnings false in
/-- Check the complete upsert through abort scripts. -/
private def group2 : List (String × Script) := [
  ("upsert", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER UNIQUE);
    INSERT INTO t VALUES(1,10),(2,20);
    INSERT INTO t VALUES(1,33) ON CONFLICT(id) DO UPDATE SET x=excluded.x RETURNING x;
    INSERT INTO t VALUES(3,33) ON CONFLICT(x) DO NOTHING; SELECT id,x FROM t ORDER BY id"),
  ("ignore", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY AUTOINCREMENT, x INTEGER UNIQUE);
    INSERT INTO t VALUES(1,10),(2,20);
    INSERT OR IGNORE INTO t(x) VALUES(20),(30) RETURNING id; SELECT id,x FROM t ORDER BY id;
    SELECT seq FROM sqlite_sequence WHERE name='t'"),
  ("replace", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER UNIQUE);
    INSERT INTO t VALUES(1,10),(2,20); INSERT OR REPLACE INTO t VALUES(1,20);
    SELECT id,x FROM t ORDER BY id"),
  ("abort", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER UNIQUE);
    INSERT INTO t VALUES(1,10),(2,20); BEGIN; INSERT OR ABORT INTO t(x) VALUES(30),(10);
    SELECT id,x FROM t ORDER BY id; COMMIT")]

set_option sql.orderWarnings false in
/-- Check the complete fail through foreign scripts. -/
private def group3 : List (String × Script) := [
  ("fail", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY AUTOINCREMENT, x INTEGER UNIQUE);
    INSERT INTO t VALUES(1,10),(2,20); BEGIN; INSERT OR FAIL INTO t(x) VALUES(30),(10);
    SELECT id,x FROM t ORDER BY id; SELECT seq FROM sqlite_sequence WHERE name='t';
    ROLLBACK; SELECT id,x FROM t ORDER BY id;
    SELECT seq FROM sqlite_sequence WHERE name='t';
    INSERT INTO t(x) VALUES(50) RETURNING id"),
  ("rollback", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER UNIQUE);
    INSERT INTO t VALUES(1,10),(2,20); BEGIN; UPDATE t SET x=9 WHERE id=1;
    INSERT OR ROLLBACK INTO t(x) VALUES(9); SELECT id,x FROM t ORDER BY id; COMMIT"),
  ("exhausted", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY AUTOINCREMENT, x INTEGER UNIQUE);
    INSERT INTO t VALUES(9223372036854775807,10); INSERT INTO t(x) VALUES(20);
    SELECT id,x FROM t ORDER BY id"),
  ("foreign", sql r"PRAGMA foreign_keys=ON; CREATE TABLE p(id INTEGER PRIMARY KEY);
    CREATE TABLE c(x INTEGER REFERENCES p(id) ON DELETE CASCADE); INSERT INTO p VALUES(1);
    INSERT INTO c VALUES(1),(NULL); INSERT INTO c VALUES(2); DELETE FROM p WHERE id=1;
    SELECT x FROM c")]

set_option sql.orderWarnings false in
/-- Check the complete toggle through raise scripts. -/
private def group4 : List (String × Script) := [
  ("toggle", sql r"CREATE TABLE p(id INTEGER PRIMARY KEY);
    CREATE TABLE c(x INTEGER REFERENCES p(id) ON DELETE CASCADE); BEGIN;
    PRAGMA foreign_keys=ON; INSERT INTO c VALUES(3); COMMIT; PRAGMA foreign_keys=ON;
    INSERT INTO c VALUES(4); SELECT x FROM c ORDER BY x"),
  ("restrict", sql r"PRAGMA foreign_keys=ON; CREATE TABLE p(id INTEGER PRIMARY KEY);
    CREATE TABLE c(x INTEGER REFERENCES p(id)); INSERT INTO p VALUES(1);
    INSERT INTO c VALUES(1); DELETE FROM p; SELECT id FROM p"),
  ("trigger", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER UNIQUE);
    CREATE TABLE audit(n INTEGER PRIMARY KEY, x INTEGER);
    CREATE TRIGGER tr AFTER INSERT ON t WHEN new.x>10 BEGIN INSERT INTO audit(x) VALUES(new.x); END;
    INSERT INTO t VALUES(1,10),(2,20); DROP TRIGGER tr; INSERT INTO t VALUES(3,30);
    SELECT x FROM audit ORDER BY n"),
  ("raise", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER UNIQUE);
    CREATE TABLE audit(n INTEGER PRIMARY KEY, x INTEGER);
    CREATE TRIGGER tr AFTER INSERT ON t BEGIN INSERT INTO audit(x) VALUES(new.x); SELECT raise(FAIL,'stop'); END;
    BEGIN; INSERT INTO t VALUES(1,99); SELECT id,x FROM t ORDER BY id;
    SELECT x FROM audit ORDER BY n; ROLLBACK; SELECT id,x FROM t ORDER BY id;
    SELECT x FROM audit ORDER BY n")]

set_option sql.orderWarnings false in
/-- Check the complete order through tie scripts. -/
private def group5 : List (String × Script) := [
  ("order", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER UNIQUE);
    CREATE TABLE audit(n INTEGER PRIMARY KEY, x INTEGER);
    CREATE TRIGGER a AFTER INSERT ON t BEGIN INSERT INTO audit(x) VALUES(1); END;
    CREATE TRIGGER b AFTER INSERT ON t BEGIN INSERT INTO audit(x) VALUES(2); END;
    INSERT INTO t VALUES(1,10); SELECT x FROM audit ORDER BY n"),
  ("copy", sql r"CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER); CREATE INDEX sx ON s(x);
    CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER); INSERT INTO s VALUES(1,20),(2,10);
    INSERT INTO t(x) SELECT x FROM s WHERE x>0; SELECT id,x FROM t ORDER BY id"),
  ("offset", sql r"CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER);
    CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER); INSERT INTO s VALUES(1,20),(2,10);
    INSERT INTO t(x) SELECT x FROM s ORDER BY id LIMIT 1 OFFSET 1;
    SELECT id,x FROM t ORDER BY id"),
  ("tie", sql r"CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER);
    CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER); INSERT INTO s VALUES(1,20),(2,10);
    INSERT INTO t(x) SELECT x FROM s ORDER BY x-x LIMIT 1; SELECT id,x FROM t ORDER BY id")]

set_option sql.orderWarnings false in
/-- Check the complete self through collect scripts. -/
private def group6 : List (String × Script) := [
  ("self", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER); INSERT INTO t VALUES(1,10),(2,20);
    INSERT INTO t(x) SELECT x FROM t ORDER BY x DESC; SELECT id,x FROM t ORDER BY id"),
  ("limited", sql r"CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER); CREATE INDEX sx ON s(x);
    CREATE TABLE t(id INTEGER PRIMARY KEY);
    INSERT INTO s VALUES(1,5),(2,-9223372036854775808);
    INSERT INTO t SELECT abs(x) FROM s WHERE x<100 LIMIT 1; SELECT id FROM t ORDER BY id"),
  ("pull", sql r"CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER);
    CREATE TABLE t(id INTEGER PRIMARY KEY);
    INSERT INTO s VALUES(1,5),(2,-9223372036854775808); INSERT INTO t VALUES(5);
    INSERT OR FAIL INTO t SELECT abs(x) FROM s; SELECT id FROM t ORDER BY id"),
  ("collect", sql r"CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER);
    CREATE TABLE t(id INTEGER PRIMARY KEY);
    INSERT INTO s VALUES(1,5),(2,-9223372036854775808); INSERT INTO t VALUES(5);
    INSERT OR FAIL INTO t SELECT abs(x) FROM s ORDER BY id DESC;
    SELECT id FROM t ORDER BY id")]

set_option sql.orderWarnings false in
/-- Check the complete mixed through bad-json scripts. -/
private def group7 : List (String × Script) := [
  ("mixed", sql r"CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER); CREATE INDEX sx ON s(x);
    CREATE TABLE t(id INTEGER PRIMARY KEY);
    INSERT INTO s VALUES(1,9223372036854775807),(2,NULL); INSERT INTO t(id) SELECT x FROM s;
    SELECT id FROM t ORDER BY id"),
  ("mixed-reverse", sql r"CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER); CREATE INDEX sx ON s(x DESC);
    CREATE TABLE t(id INTEGER PRIMARY KEY);
    INSERT INTO s VALUES(1,NULL),(2,9223372036854775807); INSERT INTO t(id) SELECT x FROM s;
    SELECT id FROM t ORDER BY id"),
  ("retain", sql r"CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER);
    CREATE TABLE t(id INTEGER PRIMARY KEY); INSERT INTO s VALUES(1,8),(2,3),(3,2);
    INSERT INTO t VALUES(3); INSERT OR FAIL INTO t SELECT x FROM s ORDER BY id;
    SELECT id FROM t ORDER BY id"),
  ("bad-json", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY);
    INSERT INTO t SELECT value FROM json_each('bad'); SELECT id FROM t ORDER BY id")]

set_option sql.orderWarnings false in
/-- Check the complete returning through aggregate scripts. -/
private def group8 : List (String × Script) := [
  ("returning", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER); INSERT INTO t VALUES(1,10),(2,20);
    UPDATE t SET x=x+1 WHERE id=1 RETURNING id,x; DELETE FROM t WHERE id=2 RETURNING x;
    SELECT id,x FROM t ORDER BY id"),
  ("pull-fault", sql r"CREATE TABLE s(x INTEGER); CREATE TABLE t(id INTEGER PRIMARY KEY);
    INSERT INTO s VALUES(5),(-9223372036854775808); INSERT INTO t SELECT abs(x) FROM s;
    SELECT changes(),total_changes(),last_insert_rowid(); SELECT count(*) FROM t"),
  ("collect-fault", sql r"CREATE TABLE s(x INTEGER); INSERT INTO s VALUES(5),(-9223372036854775808);
    INSERT INTO s SELECT abs(x) FROM s;
    SELECT changes(),total_changes(),last_insert_rowid(); SELECT count(*) FROM s"),
  ("aggregate", sql r"CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER);
    CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER); INSERT INTO s VALUES(1,20),(2,10);
    INSERT INTO t(x) SELECT sum(x) FROM s; SELECT id,x FROM t ORDER BY id")]

/-- The harness order fixes the trace digest. -/
private def fixtures := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8

/-- Only integers and NULL occur in these observations. Fail for a type change. -/
private def cell : Value → Except String String
  | .integer n => pure (toString n)
  | .null => pure "_"
  | .text _ | .blob _ | .real _ => throw "unexpected storage class"

/-- Retain direct completion counts, error codes, row order and cell boundaries. -/
private def observation (reply : BelaySqlite.Reply) (next : BelaySqlite.Connection) :
    Except String String := do
  let code ← match reply with
    | .error n => pure s!"e{n}"
    | .done n => pure s!"d{n}"
    | .rows rows => do
      let fields ← rows.mapM fun row => return String.intercalate "," (← row.mapM cell)
      pure ("r" ++ String.intercalate ";" fields)
  let ⟨some changes, some total, some last⟩ := next.counters | throw "lost a counter"
  return s!"{code}/{changes}/{total}/{last}/{if next.snapshot.isSome then 1 else 0}"

/-- The first or last scheduled source. The chosen execution determines
both the current observation and every later read in the script. -/
private def runScript (other : Bool) (script : Script) (reverseDelivery := false) : Except String String := do
  let mut state : Interaction.State := ⟨none, 0, { state := { database := {}, counters := .newConnection } }⟩
  let mut current := SqliteMigration.view state
  let mut trace := []
  for (stmt, vs) in script.statements do
    let ctx : ResolveContext := ⟨.pinned, .execution⟩
    let original := runScriptStep ctx none state.index state.connection stmt vs
    let choices := match original with
      | .ended _ => partialExecutions ctx none state.index state.connection stmt vs
      | .continued .. => original.executions
    let hidden : World BelaySqlite.Public := if other then fun d => Fin.last d.last else fun _ => 0
    let receipt := BelaySqlite.capture .pinned ⟨stmt, vs⟩ current BelaySqlite.Write.evaluate (fun _ => 0) hidden
    let some outcome := receipt.check | throw s!"invalid receipt at {state.index}"
    match outcome with
    | .gap _ =>
      let .ended _ := original | throw s!"unexpected gap at {state.index}"
      trace := "gap" :: trace
      break
    | .value (result, t) =>
      let some reference := (if other then choices.getLast? else choices.head?)
        | throw s!"no corresponding execution at {state.index}"
      let some reply := Reply.sample? reference.output | throw "missing reference sample"
      let target := state.advance reference.next
      let delivered := match reference.output, result.reply with
        | .rows rank, .rows rows =>
          if reverseDelivery then Bags.Ranked.permits rank rows
          else result.reply == SqliteMigration.reply reply
        | _, _ => result.reply == SqliteMigration.reply reply
      unless delivered && t.connection == (SqliteMigration.view target).connection &&
          t.index == target.index && t.clock.isNone do
        throw s!"reply or successor differs at {state.index}"
      trace := (← observation result.reply t.connection) :: trace
      state := target
      current := t
  return String.intercalate "|" trace.reverse

/-- Check both source orders and retain a covered execution even when the
complete listing stops. Require the sample to stop first in the latter case. -/
private def check (key : String) (script : Script) : Except String (List String) := do
  let first ← runScript false script
  if ["mixed", "mixed-reverse"].contains key then
    let last ← runScript true script
    unless first.endsWith "gap" && !last.endsWith "gap" do throw "expected a gap then a covered reply"
    return [first, last]
  unless first.endsWith "gap" == ["update", "exhausted", "collect", "bad-json"].contains key do
    throw "support boundary changed"
  if ["copy", "tie", "limited"].contains key then
    let last ← runScript true script
    unless first != last && !last.endsWith "gap" do throw "lost a source alternative"
    return [first, last]
  return [first]

/-- The first three writes vary only the RETURNING order. The fourth
varies the source order. The native recordings match the first trace
except for unsorted, where SQLite delivers insertion order. -/
private def orders : List (String × Script × String × String) := [
  ("values-order", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER);
    INSERT INTO t VALUES(1,20),(2,10) RETURNING id,x; SELECT id,x FROM t ORDER BY id",
    "d0/0/0/0/0|r1,20;2,10/2/2/2/0|r1,20;2,10/2/2/2/0",
    "d0/0/0/0/0|r2,10;1,20/2/2/2/0|r1,20;2,10/2/2/2/0"),
  ("source-order", sql r"CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER);
    CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER); INSERT INTO s VALUES(1,20),(2,10);
    INSERT INTO t(x) SELECT x FROM s ORDER BY id RETURNING id,x;
    SELECT id,x FROM t ORDER BY id",
    "d0/0/0/0/0|d0/0/0/0/0|d2/2/2/2/0|r1,20;2,10/2/4/2/0|r1,20;2,10/2/4/2/0",
    "d0/0/0/0/0|d0/0/0/0/0|d2/2/2/2/0|r2,10;1,20/2/4/2/0|r1,20;2,10/2/4/2/0"),
  ("unsorted", sql r"CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER);
    INSERT INTO t VALUES(1,20),(2,10) RETURNING x,id; SELECT id,x FROM t ORDER BY id",
    "d0/0/0/0/0|r10,2;20,1/2/2/2/0|r1,20;2,10/2/2/2/0",
    "d0/0/0/0/0|r20,1;10,2/2/2/2/0|r1,20;2,10/2/2/2/0"),
  ("transfer", sql r"CREATE TABLE s(a,b); CREATE INDEX sx ON s(b DESC,a DESC);
    INSERT INTO s VALUES(1,1),(2,1),(1,2);
    CREATE TABLE t(a UNIQUE ON CONFLICT IGNORE,b UNIQUE ON CONFLICT REPLACE);
    INSERT INTO t SELECT * FROM s; SELECT a,b FROM t ORDER BY a",
    "d0/0/0/0/0|d0/0/0/0/0|d3/3/3/3/0|d0/3/3/3/0|d3/3/6/3/0|r1,2;2,1/3/6/3/0",
    "d0/0/0/0/0|d0/0/0/0/0|d3/3/3/3/0|d0/3/3/3/0|d2/2/5/2/0|r1,2;2,1/2/5/2/0")]

/-- Check each RETURNING delivery against the original rank. Both
schedules must preserve the same reference successor, including counters.
The transfer case reaches the same cells with different change counts. -/
private def checkOrder (key : String) (script : Script) (sample alternate : String) :
    Except String Unit := do
  let first ← runScript false script
  let last ← runScript true script (key != "transfer")
  unless first == sample && last == alternate do
    throw s!"unexpected order or effects on the two paths {first} and {last}"

/-- Report whole paths so a joint native trace must match one schedule. -/
private def run : IO Unit := do
  for (key, script, sample, alternate) in orders do
    match checkOrder key script sample alternate with
    | .error msg => throw (IO.userError s!"{key} {msg}")
    | .ok _ => pure ()
  for (key, script) in fixtures do
    match check key script with
    | .error msg => throw (IO.userError s!"{key} {msg}")
    | .ok entries => for entry in entries do IO.println s!"{key}\t{entry}"

#eval run

end WriteComparison
