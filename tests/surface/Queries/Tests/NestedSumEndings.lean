import NestedDispatchCases

set_option sql.check false
set_option doc.verso true

namespace NestedDispatchCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Resolved

/-- Add one to the largest integer before subtracting one in the aggregate child.
Use the sample certificate for every other occurrence. -/
private def overflowCert : (t : Occurrences) → t.Cert
  | .nil => ()
  | .cons q cs ss =>
    let rows : List (List Value) := [[9223372036854775807],[.integer (-1)],[1]]
    let rev : List (List Value) := [[9223372036854775807],[1],[.integer (-1)]]
    let block : BlockCertificate := if q.aggregate && q.sources.length == 1 then
      {groups := [(rows, {columns := [(0, {rows := some rev})]})]} else {}
    ((block, CompoundChoices.sample _), overflowCert cs, overflowCert ss)

/-- Compare the sample with the alternate valid SUM order and inspect the public output. -/
private def sumEndings (db : Database) (script : Script) := do
  let [(stmt, ps)] := script.statements | none
  let conn := db.raw.connection {}
  let (.query q subs, _) ← (resolveStatement runContext conn.resolveState stmt).toOption | none
  let root ← q.link? subs
  let ctx := conn.queryContextAt 0 ps q subs
  let a ← root.run ctx db.raw none root.tree.sample
  let b ← root.run ctx db.raw none (overflowCert root.tree)
  return (a.valid, a.ending, b.valid, b.ending, refused (output db script))

/-- The scan order changes the ending of the sum over t. Every order overflows on u. -/
private def sums : Database := db! r"CREATE TABLE t(x INTEGER);
  INSERT INTO t VALUES (9223372036854775807),(-1),(1);
  CREATE TABLE u(x); INSERT INTO u VALUES (9223372036854775807),(1);"

/-- An invalid outer limit over a filtered derived SUM has two model endings.
The sample reaches the mismatch. A different valid sum order gives an uncertain ending.
Both native orders give datatype mismatch before the outer query reads the sum. -/
example : (sumEndings sums ((sql "SELECT s FROM (SELECT sum(x) AS s FROM t) WHERE 1 LIMIT ?") .null)
    == some (true, .mismatch, true, .may, true)) = true := by decide +kernel

/-- Both native orders overflow. In the model the successful child reaches the parent's sum.
The overflowing child gives an uncertain ending in the join. -/
example : (sumEndings sums (sql "SELECT sum(u.x) FROM (SELECT sum(x) AS s FROM t) d CROSS JOIN u")
    == some (true, .overflow false, true, .may, true)) = true := by decide +kernel

/-- The stored order filters out the sum and demands the right operand. The alternate
order overflows in the sum first. Both certificates are valid for each compound. -/
example : ([
    sql r"SELECT sum(x) FROM t HAVING sum(x)<0 UNION ALL SELECT json_extract('bad','$')",
    sql r"SELECT sum(x) FROM t HAVING sum(x)<0 UNION SELECT json_extract('bad','$')",
    sql r"SELECT sum(x) FROM t HAVING sum(x)<0 UNION ALL SELECT abs(-9223372036854775808)"
    ].all fun s => sumEndings sums s ==
      some (true, .function, true, .overflow false, true)) = true := by decide +kernel

/-- The scan order lets each direct SUM reader succeed. An order that adds one to the
maximum integer makes the derived aggregate fail before its first row. -/
example : ([
    sql r"SELECT d.customer_id FROM (SELECT sum(x) AS customer_id,count(*) AS amount FROM t) d",
    sql "SELECT s FROM (SELECT sum(x) AS s FROM t)",
    sql "SELECT * FROM (SELECT sum(x) FROM t) LIMIT 1",
    sql "SELECT s FROM (SELECT sum(x) AS s FROM t) UNION SELECT 1",
    sql "SELECT 0 WHERE 0 EXCEPT SELECT sum(x) FROM t UNION SELECT sum(x) FROM t"
    ].all fun s => sumEndings sums s ==
      some (true, .done, true, .overflow false, true)) = true := by decide +kernel

/-- The filter and join finish in the scan order. Neither reader has a definite ending
when the other certificate fails inside the aggregate. -/
example : ([
    sql "SELECT d.v FROM (SELECT sum(x) AS v FROM t) d JOIN (SELECT 1) e ON 1",
    sql "SELECT s FROM (SELECT sum(x) AS s FROM t) WHERE s<0"
    ].all fun s => sumEndings sums s ==
      some (true, .done, true, .may, true)) = true := by decide +kernel

end NestedDispatchCases
