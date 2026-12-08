import NestedChoiceCases

set_option sql.check false
set_option doc.verso true

namespace NestedDispatchCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- Observe the public step of a single SQL query with its bound parameters. -/
def output (db : Database) (s : Script) : Option Model.Output := do
  let [(stmt, params)] := s.statements | none
  return (runScriptStep runContext none 0 (db.raw.connection {}) stmt params).output

/-- Store the integers in reverse order so that the inner limit changes membership. -/
private def nums : Database := db! r"
  CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (3),(2),(1);
  CREATE VIEW v AS SELECT x FROM t LIMIT 2;"

/-- The derived source, common table and view each permit the sorted sample 2, 3. -/
example : ([
    sql "SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x",
    sql "WITH c AS (SELECT x FROM t LIMIT 2) SELECT x FROM c ORDER BY x",
    sql "SELECT x FROM v ORDER BY x"].all fun s =>
    output nums s == some (.permitted (orderedResult [[2],[3]]))) = true := by decide +kernel

/-- Four stored rows let both the inner limit of three and the outer limit of two cut. -/
private def four : Database := db! r"
  CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (4),(3),(2),(1);
  CREATE VIEW v AS SELECT x FROM t LIMIT 3;"

/-- Check the public permitted output and the supplied inner tie order for a sorted result. -/
private def accepts (db : Database) (script : Script) (order : List Value)
    (wanted : List (List Value)) : Bool := Id.run do
  let [(stmt, ps)] := script.statements | return false
  let conn := db.raw.connection {}
  let .ok (.query q subs, _) := resolveStatement runContext conn.resolveState stmt | return false
  let some root := q.link? subs | return false
  let c := NestedChoiceCases.firstChildTies [order.map fun v => ([v], [])] root.tree
  return (runScriptStep runContext none 0 conn stmt ps).output.isPermitted &&
    root.check (conn.queryContextAt 0 ps q subs) db.raw none c (orderedResult wanted)

/-- With one inner window, either the stored order or its reverse can supply the two rows.
The certificate check proves permission by {name}`runScriptPermits_of_check`. -/
example : ([
    sql "SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x",
    sql "WITH c AS (SELECT x FROM t LIMIT 2) SELECT x FROM c ORDER BY x",
    sql "SELECT x FROM v ORDER BY x"].all fun s =>
    accepts nums s [1,2,3] [[1],[2]] && accepts nums s [3,2,1] [[2],[3]]) = true := by
  decide +kernel

/-- Both windows cut. The default predicts 2, 3. Reversing the inner scan permits 1, 2. -/
example : ([
    sql "SELECT x FROM (SELECT x FROM t LIMIT 3) ORDER BY x LIMIT 2",
    sql "WITH c AS (SELECT x FROM t LIMIT 3) SELECT x FROM c ORDER BY x LIMIT 2",
    sql "SELECT x FROM v ORDER BY x LIMIT 2"].all fun s =>
    output four s == some (.permitted (orderedResult [[2],[3]])) &&
      accepts four s [1,2,3,4] [[1],[2]]) = true := by decide +kernel

/-- The window skips the overflowing derived sum at zero and demands it at one. -/
example :
    (let db := db! r"CREATE TABLE t(x); INSERT INTO t VALUES (9223372036854775807),(1);"
     let s := sql "SELECT * FROM (SELECT sum(x) FROM t) LIMIT ?"
     output db (s (.integer 1)) == some (.error ExecutionError.integerOverflow.primaryCode) &&
       output db (s (.integer 0)) == some (.rows [])) = true := by decide +kernel

/-- The skipped UNION ALL operand has an unbound window. The public listing keeps the first row. -/
example :
    (output nums ((sql "SELECT 1 UNION ALL SELECT x FROM (SELECT x FROM t LIMIT ?) LIMIT 1")
      .null) == some (.rows (orderedResult [[1]]))) = true := by decide +kernel

/-- Test the public refusal without depending on the diagnostic text. -/
def refused : Option Model.Output → Bool
  | some (.unmodeled _) => true
  | _ => false

/-- The linked block reads the same four integer IDs from each child ranking.
Both JSON aggregates therefore have a successful sample. -/
example :
    (let db := db! r"CREATE TABLE t(id,x); INSERT INTO t VALUES (1,3),(2,1),(3,2),(4,1);"
     let sample := orderedResult [[Value.text "[1,2,3,4]".toUTF8.toList]]
     [sql "SELECT json_group_array(id) FROM (SELECT id FROM t)",
      sql "SELECT json_group_array(id) FROM (SELECT id FROM t ORDER BY id)"].all fun s =>
       output db s == some (.permitted sample)) = true := by decide +kernel

/-- Issue 542: the child gives one row but its concatenation can change.
The linked readiness check needs equal bags and refuses the constant sum. -/
example :
    (let db := db! r"CREATE TABLE t(x); INSERT INTO t VALUES (1),(2);"
     refused (output db (sql "SELECT sum(1) FROM (SELECT group_concat(x) AS s FROM t)"))) =
       true := by decide +kernel

/-- A fixed bag of integers can overflow in one order and succeed in another.
The linked readiness check refuses the parent sum. -/
example :
    (let db := db! r"CREATE TABLE u(x); INSERT INTO u VALUES (9223372036854775807),(1),(-1);"
     refused (output db (sql "SELECT sum(x) FROM (SELECT x FROM u)"))) = true := by decide +kernel

/-- An unordered set operation with three distinct rows cannot fix this cut. -/
example :
    (output nums (sql "SELECT * FROM (SELECT x FROM t UNION SELECT x FROM t LIMIT 2)") ==
      some (.unmodeled "the model gives no result for this query")) = true := by decide +kernel

/-- The two NOCASE spellings leave the UNION representative uncertain. -/
example :
    (let db := db! r"CREATE TABLE t(x TEXT COLLATE NOCASE); INSERT INTO t VALUES ('a'),('A');"
     refused (output db (sql "SELECT x FROM t UNION SELECT 'a'"))) = true := by decide +kernel

/-- A single spelling gives the same visible UNION row for every representative. -/
example :
    (let db := db! r"CREATE TABLE t(x TEXT COLLATE NOCASE); INSERT INTO t VALUES ('a'),('a');"
     output db (sql "SELECT x FROM t UNION SELECT 'a'") ==
       some (.rows (orderedResult [[.text "a".toUTF8.toList]]))) = true := by decide +kernel

/-- The outer concatenation reads the binary order of the records kept by DISTINCT. -/
example :
    (let db := db! r"CREATE TABLE s(c TEXT COLLATE NOCASE, g, n);
       INSERT INTO s VALUES ('A',2,2),('A',1,0),('a',1,2),('B',3,2);"
     refused (output db (sql r"SELECT group_concat(k) FROM
       (SELECT DISTINCT +c AS k,max(n) FROM s GROUP BY 1,g ORDER BY +c COLLATE BINARY)"))) =
       true := by decide +kernel

/-- SQLite returns the row of the first operand and does not run the overflowing sum.
The model has no rule that skips the right operand, so the public output is unmodeled.
A NULL row is not a possible result: the sum can only fail. -/
example :
    (let db := db! r"CREATE TABLE t(x); INSERT INTO t VALUES (1),(2);
       CREATE TABLE u(x); INSERT INTO u VALUES (9223372036854775807),(1);"
     [sql r"SELECT 1 FROM (SELECT group_concat(x) FROM t)
        UNION ALL SELECT sum(x) FROM u LIMIT 1",
      sql r"SELECT 1 FROM (SELECT group_concat(x) AS s FROM t) WHERE 1
        UNION ALL SELECT sum(x) FROM u LIMIT 1",
      sql r"SELECT 1 FROM (SELECT group_concat(x) AS s FROM t) WHERE s=s
        UNION ALL SELECT sum(x) FROM u LIMIT 1"].all fun s => refused (output db s)) =
      true := by decide +kernel

/-- The order on x puts the tied IDs 2 and 4 first, in either order. Public dispatch gives
a permitted sample ({name}`Model.Output.isPermitted`), not one exact concatenation. -/
example :
    (let db := db! r"CREATE TABLE t(id INTEGER,x INTEGER);
       INSERT INTO t VALUES (1,3),(2,1),(3,2),(4,1);"
     (output db (sql "SELECT group_concat(id) FROM (SELECT id,x FROM t ORDER BY x)")).any
       Model.Output.isPermitted) = true := by decide +kernel

/-- A fallible JSON call on valid input supplies the exact integer to its parent. -/
example : (output nums (sql "SELECT x FROM (SELECT json_extract('1','$') AS x)") ==
    some (.rows (orderedResult [[1]]))) = true := by decide +kernel

/-- NOCASE allows either spelling. The sample retains the first spelling in stored order. -/
example :
    (let db := db! r"CREATE TABLE t(x TEXT COLLATE NOCASE); INSERT INTO t VALUES ('a'),('A');"
     output db (sql "SELECT DISTINCT x FROM (SELECT x FROM t)") ==
       some (.permitted (orderedResult [[.text "a".toUTF8.toList]]))) = true := by decide +kernel

end NestedDispatchCases
