import Belay

set_option doc.verso true
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-! Observable consequences of TEMP trigger binding, ordering and atomicity. -/

namespace SchemaTriggerExamples

open Belay.Sqlite

/-- A new connection with both schemas empty. -/
def start := Database.empty.withTemp Database.empty

/-- A shadow cannot steal a live binding. Dropping the shadow retains
the trigger. Dropping its actual target removes it.
Proof sketch: reduce the complete session and observe each insertion. -/
theorem shadow :
    ((sql r"CREATE TABLE t(x); CREATE TEMP TABLE log(x);
      CREATE TEMP TRIGGER tr AFTER INSERT ON t BEGIN INSERT INTO log VALUES(new.x); END;
      CREATE TEMP TABLE t(x); INSERT INTO t VALUES(2); INSERT INTO main.t VALUES(1);
      DROP TABLE temp.t; INSERT INTO t VALUES(3); DROP TABLE t;
      CREATE TABLE t(x); INSERT INTO t VALUES(4); SELECT x FROM log ORDER BY x").runSession start).outputs =
    [.done 0, .done 0, .done 0, .done 0, .done 1, .done 1, .done 0, .done 1, .done 0,
     .done 0, .done 1, Output.ordered [[1],[3]]] := by decide +kernel

/-- A persistent trigger writes only MAIN. A TEMP trigger can reach
a private table which then fires another trigger back into MAIN.
Proof sketch: inspect each same-position table after the nested run. -/
theorem nested :
    ((sql r"CREATE TABLE t(x); CREATE TABLE log(x); CREATE TEMP TABLE log(x);
      CREATE TRIGGER tr AFTER INSERT ON t BEGIN INSERT INTO log VALUES(100); END;
      CREATE TEMP TRIGGER tr AFTER INSERT ON main.t BEGIN INSERT INTO log VALUES(new.x); END;
      CREATE TEMP TRIGGER back AFTER INSERT ON temp.log BEGIN INSERT INTO t VALUES(new.x+1); END;
      INSERT INTO t VALUES(1); SELECT x FROM t ORDER BY x;
      SELECT x FROM main.log; SELECT x FROM temp.log").runSession start).outputs =
    [.done 0, .done 0, .done 0, .done 0, .done 0, .done 0, .done 1,
     Output.ordered [[1],[2]], Output.bag [[100],[100]], Output.bag [[1]]] := by decide +kernel

/-- A failed statement restores both images but retains credit for the
completed nested INSERT. Proof sketch: evaluate the statement and counters. -/
theorem abort :
    ((sql r"CREATE TABLE t(x); CREATE TEMP TABLE log(x);
      CREATE TEMP TRIGGER tr AFTER INSERT ON main.t BEGIN
      INSERT INTO log VALUES(new.x); SELECT raise(ABORT,'stop'); END;
      BEGIN; INSERT INTO t VALUES(3); SELECT count(*) FROM t; SELECT count(*) FROM log;
      SELECT changes(), total_changes(), last_insert_rowid(); ROLLBACK").runSession start).outputs =
    [.done 0, .done 0, .done 0, .done 0, .error 19, Output.bag [[0]], Output.bag [[0]],
     Output.bag [[0,1,1]], .done 0] := by decide +kernel

/-- FAIL publishes both reached images. The transaction can still roll
both back. Proof sketch: evaluate the two observations on each side. -/
theorem fail :
    ((sql r"CREATE TABLE t(x); CREATE TEMP TABLE log(x);
      CREATE TEMP TRIGGER tr AFTER INSERT ON main.t BEGIN
      INSERT INTO log VALUES(new.x); SELECT raise(FAIL,'stop'); END;
      BEGIN; INSERT INTO t VALUES(3); SELECT x FROM t; SELECT x FROM log;
      SELECT changes(), total_changes(), last_insert_rowid(); ROLLBACK;
      SELECT x FROM t; SELECT x FROM log").runSession start).outputs =
    [.done 0, .done 0, .done 0, .done 0, .error 19, Output.bag [[3]], Output.bag [[3]],
     Output.bag [[1,2,1]], .done 0, Output.bag [], Output.bag []] := by decide +kernel

/-- A fifth TEMP trigger grows the hash and changes the relative order
of earlier triggers. Proof sketch: read the log by increasing integer key. -/
theorem growth :
    ((sql r"CREATE TABLE t(x); CREATE TEMP TABLE log(i INTEGER PRIMARY KEY,x);
      CREATE TEMP TRIGGER t0 AFTER INSERT ON main.t BEGIN INSERT INTO log(x) VALUES(0); END;
      CREATE TEMP TRIGGER t1 AFTER INSERT ON main.t BEGIN INSERT INTO log(x) VALUES(1); END;
      CREATE TEMP TRIGGER t2 AFTER INSERT ON main.t BEGIN INSERT INTO log(x) VALUES(2); END;
      CREATE TEMP TRIGGER t3 AFTER INSERT ON main.t BEGIN INSERT INTO log(x) VALUES(3); END;
      INSERT INTO t VALUES(0); SELECT x FROM log ORDER BY i;
      CREATE TEMP TRIGGER t4 AFTER INSERT ON main.t BEGIN INSERT INTO log(x) VALUES(4); END;
      INSERT INTO t VALUES(1); SELECT x FROM log ORDER BY i").runSession start).outputs =
    [.done 0, .done 0, .done 0, .done 0, .done 0, .done 0, .done 1,
      Output.ordered [[0],[1],[2],[3]], .done 0, .done 1,
      Output.ordered [[0],[1],[2],[3],[3],[4],[2],[1],[0]]] := by decide +kernel

/-- A new shadow changes how ALTER parses the unqualified target.
The earlier trigger has no target on reload. An explicit MAIN target
follows its table. Proof sketch: compare both logs after the rename. -/
theorem qualifiedRename :
    ((sql r"CREATE TABLE t(x); CREATE TEMP TABLE log(x);
      CREATE TEMP TRIGGER a AFTER INSERT ON t BEGIN INSERT INTO log VALUES(1); END;
      CREATE TEMP TRIGGER b AFTER INSERT ON main.t BEGIN INSERT INTO log VALUES(2); END;
      CREATE TEMP TABLE t(x); ALTER TABLE main.t RENAME TO u;
      INSERT INTO main.u VALUES(3); INSERT INTO temp.t VALUES(4);
      SELECT x FROM log ORDER BY x").runSession start).outputs =
    [.done 0, .done 0, .done 0, .done 0, .done 0, .done 0, .done 1, .done 1,
      Output.ordered [[2]]] := by decide +kernel

/-- An earlier TEMP table is visible when ALTER reloads a later trigger.
Proof sketch: only the insertion into the new TEMP target is logged. -/
theorem rebound :
    ((sql r"CREATE TABLE m(x); CREATE TEMP TABLE dummy(x); CREATE TEMP TABLE log(x);
      CREATE TEMP TRIGGER tr AFTER INSERT ON m BEGIN INSERT INTO log VALUES(new.x); END;
      ALTER TABLE temp.dummy RENAME TO m; INSERT INTO main.m VALUES(1);
      INSERT INTO temp.m VALUES(2); SELECT x FROM log").runSession start).outputs =
    [.done 0, .done 0, .done 0, .done 0, .done 0, .done 1, .done 1,
      Output.bag [[2]]] := by decide +kernel

/-- The destination of a trigger step is rewritten by spelling. The
subquery retains its resolved TEMP source. Proof sketch: compare the
stored definition to the one written directly. The nested write with
a subquery remains outside the execution profile. -/
theorem renameDestination :
    let renamed := (sql r"CREATE TABLE t(x); CREATE TABLE target(v); CREATE TEMP TABLE target(v);
      CREATE TEMP TRIGGER tr AFTER INSERT ON main.t BEGIN
      INSERT INTO target VALUES((SELECT v FROM target)); END;
      ALTER TABLE main.target RENAME TO u").runSession start
    let expected := (sql r"CREATE TABLE t(x); CREATE TABLE u(v); CREATE TEMP TABLE target(v);
      CREATE TEMP TRIGGER tr AFTER INSERT ON main.t BEGIN
      INSERT INTO u VALUES((SELECT v FROM target)); END").runSession start
    renamed.outputs = [.done 0, .done 0, .done 0, .done 0, .done 0] ∧
      expected.outputs = [.done 0, .done 0, .done 0, .done 0] ∧
      renamed.connection.state.database.temp.catalog = expected.connection.state.database.temp.catalog := by
  decide +kernel

/-- Column renames reach private views. A rejected DROP COLUMN leaves
both the table and the dependent view intact. Proof sketch: read the
view after both the successful and the unsuccessful ALTER. -/
theorem privateView :
    ((sql r"CREATE TABLE t(x,y); CREATE TEMP VIEW v AS SELECT x FROM main.t;
      INSERT INTO t VALUES(1,2); ALTER TABLE t RENAME COLUMN x TO z;
      SELECT * FROM v; ALTER TABLE t DROP COLUMN z; SELECT * FROM v; SELECT z FROM t").runSession start).outputs =
    [.done 0, .done 0, .done 1, .done 0, Output.bag [[1]], .error 1,
      Output.bag [[1]], Output.bag [[1]]] := by decide +kernel

/-- A data-only rollback preserves the grown hash after a deletion.
Rolling back a schema edit reloads the four surviving triggers from
catalog order. Proof sketch: compare both ordered traces. -/
theorem rollbackOrder :
    ((sql r"CREATE TABLE t(x); CREATE TEMP TABLE log(i INTEGER PRIMARY KEY,x);
      CREATE TEMP TRIGGER t0 AFTER INSERT ON main.t BEGIN INSERT INTO log(x) VALUES(0); END;
      CREATE TEMP TRIGGER t1 AFTER INSERT ON main.t BEGIN INSERT INTO log(x) VALUES(1); END;
      CREATE TEMP TRIGGER t2 AFTER INSERT ON main.t BEGIN INSERT INTO log(x) VALUES(2); END;
      CREATE TEMP TRIGGER t3 AFTER INSERT ON main.t BEGIN INSERT INTO log(x) VALUES(3); END;
      CREATE TEMP TRIGGER t4 AFTER INSERT ON main.t BEGIN INSERT INTO log(x) VALUES(4); END;
      DROP TRIGGER t4; BEGIN; INSERT INTO log(x) VALUES(9); ROLLBACK;
      INSERT INTO t VALUES(1); SELECT x FROM log ORDER BY i;
      BEGIN; CREATE TABLE q(x); DROP TABLE q; ROLLBACK;
      INSERT INTO t VALUES(2); SELECT x FROM log ORDER BY i").runSession start).outputs =
    [.done 0, .done 0, .done 0, .done 0, .done 0, .done 0, .done 0, .done 0, .done 0, .done 1,
      .done 0, .done 1, Output.ordered [[3],[2],[1],[0]], .done 0, .done 0, .done 0, .done 0, .done 1,
      Output.ordered [[3],[2],[1],[0],[0],[1],[2],[3]]] := by decide +kernel

#print axioms rollbackOrder
#print axioms qualifiedRename
#print axioms rebound
#print axioms renameDestination
#print axioms privateView

#print axioms shadow
#print axioms nested
#print axioms abort
#print axioms fail
#print axioms growth

end SchemaTriggerExamples
