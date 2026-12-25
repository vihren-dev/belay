import Belay

set_option doc.verso true

/-! Public proofs of {name}`Belay.Sqlite.Script.observeSchemas` on a connection
from {name}`Belay.Sqlite.Database.withTemp`. Both catalogs put t at position zero. -/

namespace SchemaReadExamples
open Belay.Sqlite

set_option maxRecDepth 4096

/-- A persistent table and a second name absent from TEMP. -/
def persistent : Database := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (11);
  CREATE TABLE other(x INTEGER); INSERT INTO other VALUES (33)"

/-- A private table at the same local position as its persistent namesake. -/
def localImage : Database := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (22)"

/-- Both databases are visible in this observation. -/
def both := persistent.withTemp localImage

/-- The same local position in two catalogs yields different values.
Proof sketch: reduce the public observation in the kernel. -/
theorem qualified :
    (sql r"SELECT m.x, s.x FROM main.t AS m, temp.t AS s").observeSchemas both =
      Output.bag [[11, 22]] := by decide +kernel

/-- Unqualified t selects TEMP while other still selects MAIN.
Proof sketch: reduce the join and its bound comparison in the kernel. -/
theorem shadow :
    (sql r"SELECT t.x, o.x FROM t JOIN other o ON o.x = t.x + ?1" 11).observeSchemas both =
      Output.bag [[22, 33]] := by decide +kernel

/-- A missing qualified table cannot fall through to MAIN.
Proof sketch: reduce resolution and the resulting error code. -/
theorem missing :
    (sql r"SELECT * FROM TeMp.other").observeSchemas both = .error 1 := by decide +kernel

/-- Empty TEMP leaves unqualified lookup in MAIN.
Proof sketch: compute the resulting row in the kernel. -/
theorem fallback :
    (sql r"SELECT x FROM t").observeSchemas (persistent.withTemp Database.empty) =
      Output.bag [[11]] := by decide +kernel

/-- The read cannot reinterpret an initial source as either current image,
execute a write or ignore a trailing statement. -/
def refused (script : Script) : Bool :=
  match script.observeSchemas both with
  | .unmodeled _ => true
  | _ => false

#guard refused (sql r"SELECT x FROM before.t")
#guard refused (sql r"DELETE FROM t")
#guard refused (sql r"SELECT x FROM t; SELECT x FROM t")
example : (sql r"SELECT x FROM t WHERE x IN (SELECT x FROM t)").observeSchemas both =
    Output.bag [[22]] := by decide +kernel

example : (sql r"SELECT main.z.x, temp.t.x FROM main.t AS z, temp.t").observeSchemas both =
    Output.bag [[11, 22]] := by decide +kernel

example : (sql r"SELECT x FROM t WHERE x IN (SELECT x FROM main.t)").observeSchemas both =
    Output.bag [] := by decide +kernel

/-- A specification can observe three different rows with the same
local table position. Proof sketch: compute the three scans in the kernel. -/
theorem threeOrigins :
    (sql r"SELECT b.x, m.x, s.x FROM before.t b, main.t m, temp.t s").observeSchemas
      both (initial := some (db! r"CREATE TABLE t(x); INSERT INTO t VALUES(44)")) =
      Output.bag [[44, 11, 22]] := by decide +kernel

/-- A single-image operation cannot accept a TEMP destination. Its
first statement ends the run before either MAIN mutation executes. -/
def singleImageRefuses (script : Script) : Bool :=
  match (persistent.raw.run script).outputs with
  | [.unmodeled _] => true
  | _ => false

#guard singleImageRefuses (sql r"CREATE TEMP TABLE private(x); DELETE FROM t")
#guard singleImageRefuses (sql r"DELETE FROM temp.t; SELECT x FROM t")
#guard singleImageRefuses (sql r"DROP TABLE temp.t; SELECT x FROM t")

/-- A backup copies rows across catalogs while the transaction is open.
Rolling back restores MAIN and removes the private table.
Proof sketch: reduce the complete script including the two final lookups. -/
theorem backup :
    ((sql r"BEGIN; CREATE TEMP TABLE t(x); INSERT INTO t SELECT x FROM main.t;
        DELETE FROM main.t; SELECT x FROM temp.t; SELECT x FROM main.t;
        ROLLBACK; SELECT x FROM main.t; SELECT x FROM temp.t").runSession
          (persistent.withTemp Database.empty)).outputs =
      [.done 0, .done 0, .done 1, .done 1, Output.bag [[11]], Output.bag [],
       .done 0, Output.bag [[11]], .error 1] := by decide +kernel

/-- An unqualified reference in a persistent view stays in MAIN.
A TEMP view searches again when its shadowing table disappears.
Proof sketch: reduce two scripts on the same connection. -/
theorem viewSearch :
    let setup := (sql r"CREATE VIEW v AS SELECT x FROM t;
      CREATE TEMP VIEW w AS SELECT x FROM t").runSession both
    ((sql r"SELECT * FROM v; SELECT * FROM w; DROP TABLE temp.t;
      SELECT * FROM w").runSession setup.connection).outputs =
      [Output.bag [[11]], Output.bag [[22]], .done 0, Output.bag [[11]]] := by decide +kernel

/-- A parent in MAIN cannot satisfy a private foreign key. Supplying
the parent in TEMP makes the same value legal, even when read from MAIN.
Proof sketch: execute the two attempts and check the row after each. -/
theorem localParent :
    ((sql r"PRAGMA foreign_keys=ON; CREATE TABLE p(x PRIMARY KEY);
      CREATE TEMP TABLE p(x PRIMARY KEY); CREATE TEMP TABLE c(x REFERENCES p);
      INSERT INTO main.p VALUES(1); INSERT INTO temp.c VALUES(1);
      SELECT count(*) FROM temp.c; INSERT INTO temp.p VALUES(1);
      INSERT INTO c SELECT x FROM main.p; SELECT x FROM temp.c").runSession
        (Database.empty.withTemp Database.empty)).outputs =
      [.done 0, .done 0, .done 0, .done 0, .done 1, .error 19, Output.bag [[0]],
       .done 1, .done 1, Output.bag [[1]]] := by decide +kernel

/-- A failing ordered copy retains its successful prefix under FAIL.
Rollback removes exactly that prefix. Proof sketch: compute the counts
before and after rollback on the same connection. -/
theorem partialCopy :
    ((sql r"CREATE TABLE src(x); INSERT INTO src VALUES(1),(2);
      CREATE TEMP TABLE dest(x UNIQUE); INSERT INTO dest VALUES(2); BEGIN;
      INSERT OR FAIL INTO temp.dest SELECT x FROM main.src ORDER BY x;
      SELECT count(*) FROM dest; ROLLBACK; SELECT count(*) FROM dest").runSession
        (Database.empty.withTemp Database.empty)).outputs =
      [.done 0, .done 2, .done 0, .done 1, .done 0, .error 19, Output.bag [[2]],
       .done 0, Output.bag [[1]]] := by decide +kernel

/-- A program branches on the copied rows and continues in the same
transaction. The statement chosen from the observation writes only TEMP. -/
def copyIfFound : Sql Unit := do
  let rows ← send (sql r"BEGIN; SELECT x FROM main.t")
  if rows = [.done 0, Output.bag [[11]]] then
    let _ ← send (sql r"INSERT INTO temp.t SELECT x FROM main.t")
    pure ()

/-- The next script sees the private row until the transaction rolls back.
Proof sketch: reduce the two calls and compare the rows in the kernel. -/
theorem continued :
    let run := copyIfFound.runSession both
    ((sql r"SELECT x FROM t; ROLLBACK; SELECT x FROM t").runSession run.connection).outputs =
      [Output.bag [[22], [11]], .done 0, Output.bag [[22]]] := by decide +kernel

#print axioms threeOrigins
#print axioms localParent
#print axioms partialCopy
#print axioms continued
#print axioms Sql.runSession_valid
#print axioms backup
#print axioms viewSearch
#print axioms qualified
#print axioms shadow
#print axioms missing
#print axioms fallback

end SchemaReadExamples
