import Belay

set_option sql.check false
set_option doc.verso true

/-! Check the endings of resolved statements with nested windows and aggregate demand. -/

namespace NestedReadinessCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Resolved

/-- Resolve and link the statement before testing its readiness. A missing outer option
means resolution or linking failed. The inner option preserves the coverage decision. -/
private def readiness (db : Database) (script : Script) (params : List Value := []) :
    Option (Option RunEnd) := do
  let (stmt, _) ← script.statements.head?
  let conn := db.raw.connection {}
  let (.query q subs, _) ← (resolveStatement runContext conn.resolveState stmt).toOption | none
  let root ← q.link? subs
  return root.readiness (statementContext 0 {} params db.raw subs) db.raw none

/-- The scan order sums to the largest integer. Another order overflows. -/
private def mixed : Database := db! r"
  CREATE TABLE t(x INTEGER);
  INSERT INTO t VALUES (9223372036854775807),(-1),(1);"

/-- Every order overflows. -/
private def large : Database := db! r"
  CREATE TABLE t(x INTEGER);
  INSERT INTO t VALUES (9223372036854775807),(1);"

/-- All sums on these rows fit. The view and CTE resolve to derived sources. -/
private def small : Database := db! r"
  CREATE TABLE t(x INTEGER);
  INSERT INTO t VALUES (7),(-1),(1);
  CREATE VIEW v AS SELECT x FROM t LIMIT 2;"

/-- The zero window skips the sum. A window of one asks for its first row. -/
example :
    (let script := (sql "SELECT * FROM (SELECT sum(x) FROM t) LIMIT ?") .null
     readiness large script [.integer 0] = some (some .done) ∧
     readiness large script [.integer 1] = some (some (.overflow false))) := by decide +kernel

/-- The A17 projection requires the inner sum. A choice-dependent overflow refuses it.
On the small rows the same SQL gives seven for every aggregate order. -/
private def projectedSum := sql r"SELECT d.customer_id FROM
  (SELECT sum(x) AS customer_id, count(*) AS amount FROM t) d"

/-- The public row claim on safe data and the two readiness answers exercise A17. -/
example : (small.run (query projectedSum rfl)).returnsBag [[.integer 7]] ∧
    readiness small projectedSum = some (some .done) ∧
    readiness mixed projectedSum = some (some .may) := by decide +kernel

/-- An unordered child cut gives uncertain rows but cannot fail. An order-sensitive
aggregate over an ordered child can also finish for every choice. -/
example : readiness small (sql "SELECT x FROM v ORDER BY x") = some (some .done) ∧
    readiness small (sql "WITH a AS (SELECT x FROM t LIMIT 2) SELECT x FROM a") =
      some (some .done) ∧
    readiness small (sql "SELECT group_concat(x) FROM (SELECT x FROM t ORDER BY x)") =
      some (some .done) := by decide +kernel

/-- A direct compound can skip an operand whose bad window supplies no ranking. -/
example : readiness small ((sql r"SELECT 1 UNION ALL SELECT x FROM
    (SELECT x FROM t LIMIT ?) LIMIT 1") .null) [.null] = some none := by decide +kernel

/-- The left window controls whether the direct compound reaches the overflowing right sum. -/
example : readiness mixed (sql r"SELECT x FROM (SELECT x FROM t LIMIT 1) WHERE x > 0
    UNION ALL SELECT sum(x) FROM t WHERE x > 0 LIMIT 1") = some (some .may) := by decide +kernel

end NestedReadinessCases
