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
#guard refused (sql r"SELECT x FROM t WHERE x IN (SELECT x FROM t)")

#print axioms qualified
#print axioms shadow
#print axioms missing
#print axioms fallback

end SchemaReadExamples
