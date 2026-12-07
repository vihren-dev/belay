import Belay

set_option sql.check false
set_option doc.verso true

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

namespace ExpressionListingCases

/-- Two input orders give different concatenations. The second table can overflow on a sum. -/
private def db : Database := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2);
  CREATE TABLE u(x INTEGER); INSERT INTO u VALUES (9223372036854775807),(1);
  CREATE TABLE o(g INTEGER); INSERT INTO o VALUES (1),(2),(1);"

/-- The body admission and root readiness checks still refuse these four statements. -/
example :
    let declined := some (Output.unmodeled
      "the model does not describe what SQLite does for this statement on this database")
    (sql r"SELECT (SELECT group_concat(x) FROM t HAVING count(*)>0)").outputOn db = declined ∧
    (sql r"SELECT (SELECT group_concat(x) FROM t GROUP BY x>0)").outputOn db = declined ∧
    (sql r"SELECT sum(x) FROM t WHERE (SELECT group_concat(x) FROM t)='1,2'").outputOn db =
      declined ∧
    (sql r"SELECT sum(x) FROM u WHERE (SELECT group_concat(x) FROM t)='1,2'").outputOn db =
      declined := by decide +kernel

/-- Resolution refuses the bare scalar next to a root aggregate before dispatch. -/
example : (sql r"SELECT group_concat(x),(SELECT 1) FROM t").outputOn db =
    some (.unmodeled ("a result column outside GROUP BY in an aggregate query is not modeled; " ++
      "group by it or aggregate it")) := by decide +kernel

/-- A fixed scalar leaves both possible first outer rows in the public listing. -/
example : (sql r"SELECT g,(SELECT 1) FROM o LIMIT 1").outputOn db =
    some (.oneOf [orderedResult [[1,1]], orderedResult [[2,1]]]) := by decide +kernel

/-- The tied body has two possible heads for each of thirteen distinct enclosing rows.
The public sample uses the written first arm for every row. -/
example :
    let outerDb := db! r"CREATE TABLE o(g INTEGER,id INTEGER);
      INSERT INTO o VALUES (1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
        (1,8),(1,9),(1,10),(1,11),(1,12),(1,13);"
    let rows := (List.range 13).map fun i => [Value.integer (Int.ofNat (i + 1)), 9]
    (sql r"SELECT id,(SELECT v FROM (SELECT 9 AS v,1 AS k UNION ALL SELECT 3,1)
      WHERE k=o.g ORDER BY k) FROM o").outputOn outerDb =
      some (.permitted [Bags.Bag.ofList rows]) := by decide +kernel

end ExpressionListingCases
