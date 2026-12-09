import SelectDerivedSupport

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

/-- The aggregate child of the resolved A17 example. -/
private def sumChild : Query :=
  let found : Option Query := do
    let stmt := projectedSum.statements[0].1
    let (.query _ [q], _) ← (resolveStatement runContext
      (small.raw.connection {}).resolveState stmt).toOption | none
    guard q.aggregate
    return q
  found.get (by decide +kernel)

/-- On the small rows the aggregate satisfies {name}`SelectDerivedCases.AggregateReturns`.
{name}`LinkedRoot.readiness_run` fixes the ending. {name}`LinkedRoot.sound` and
{name}`LinkedRoot.meaning_of_onlyRanking` fix the projected bag. -/
example : SelectDerivedCases.AggregateReturns sumChild small [[.integer 7, .integer 3]] := by
  intro _ root linked
  let linkedRoot := (SelectDerivedCases.derivedQuery.link? [sumChild]).get (by decide +kernel)
  have same : linkedRoot = root := by
    exact Option.some.inj ((Option.some_get _).trans linked)
  subst root
  let ctx := statementContext 0 {} [] small.raw [sumChild]
  have ready : linkedRoot.readiness ctx small.raw none = some .done := by decide +kernel
  let rank := [Bags.Bag.ofList [[Value.integer 7]]]
  have listed : linkedRoot.onlyRanking ctx small.raw none = some rank := by decide +kernel
  dsimp only
  intro c valid
  obtain ⟨r, ran, ending, inputs⟩ := linkedRoot.readiness_run ctx small.raw none ready
    (by decide) c valid
  refine ⟨r, ran, ending, Bags.Bag.ofList_eq_iff.mp ?_⟩
  have allowed := linkedRoot.sound ctx small.raw none c r ran valid (inputs rfl)
  rw [linkedRoot.meaning_of_onlyRanking ctx small.raw none listed] at allowed
  have bag := Bags.Ranked.arrange_toBag (Bags.Ranked.arrange_map_ofList r.groups)
  change r.ranked.toBag.arrange r.groups.flatten at bag
  change r.ranked = rank at allowed
  rw [allowed] at bag
  exact (Bags.Bag.arrange_apply _ _).mp bag

/-- The outer aggregate on fixed rows still has its own choices. Its successful
scan order on the maximum integer, −1, 1 cannot justify success for every valid aggregate order. -/
example : readiness mixed (sql "SELECT sum(x) FROM (SELECT x FROM t)") =
    some (some .may) := by decide +kernel

/-- An unordered child cut gives uncertain rows but cannot fail. An order-sensitive
aggregate over an ordered child can also finish for every choice. -/
example : readiness small (sql "SELECT x FROM v ORDER BY x") = some (some .done) ∧
    readiness small (sql "WITH a AS (SELECT x FROM t LIMIT 2) SELECT x FROM a") =
      some (some .done) ∧
    readiness small (sql "SELECT group_concat(x) FROM (SELECT x FROM t ORDER BY x)") =
      some (some .done) := by decide +kernel

/-- The window of a direct chain binds before its left operand. Materializing a UNION
runs the same failing left aggregate first. These examples check {name}`LinkedRoot.readiness`
on the resolved operands and a NULL parameter. -/
example :
    readiness large ((sql "SELECT sum(x) FROM t UNION ALL SELECT 0 LIMIT ?") .null) [.null] =
      some (some .mismatch) ∧
    readiness large ((sql "SELECT sum(x) FROM t UNION SELECT 0 LIMIT ?") .null) [.null] =
      some (some (.overflow false)) := by decide +kernel

/-- The window of an ordered compound binds first. The direct chain with a bound
nonzero limit must read the left aggregate and report its overflow. -/
example :
    readiness large ((sql "SELECT sum(x) FROM t UNION SELECT 0 ORDER BY 1 LIMIT ?") .null)
      [.null] = some (some .mismatch) ∧
    readiness large (sql "SELECT sum(x) FROM t UNION ALL SELECT 0 LIMIT 1") =
      some (some (.overflow false)) := by decide +kernel

/-- After the fixed left row fills the direct window, either ending of the right
SUM gives success. If an empty left input supplies no row, its right term must run. -/
example : readiness mixed (sql "SELECT 0 UNION ALL SELECT sum(x) FROM t LIMIT 1") =
    some (some .done) ∧
    readiness large (sql "SELECT 0 WHERE 0 UNION ALL SELECT sum(x) FROM t LIMIT 1") =
      some (some (.overflow false)) := by decide +kernel

/-- The three-term direct chain fills its window before it reads the uncertain
SUM. With an empty first and second operand it reaches the failing sum. -/
example : readiness mixed (sql "SELECT 1 UNION ALL SELECT 2 UNION ALL SELECT sum(x) FROM t LIMIT 1")
      = some (some .done) ∧
    readiness large (sql r"SELECT 1 WHERE 0 UNION ALL SELECT 2 WHERE 0
      UNION ALL SELECT sum(x) FROM t LIMIT 1") = some (some (.overflow false)) := by decide +kernel

/-- A direct compound can skip an operand whose bad window supplies no ranking. -/
example : readiness small ((sql r"SELECT 1 UNION ALL SELECT x FROM
    (SELECT x FROM t LIMIT ?) LIMIT 1") .null) [.null] = some none := by decide +kernel

/-- The left window controls whether the direct compound reaches the overflowing right sum. -/
example : readiness mixed (sql r"SELECT x FROM (SELECT x FROM t LIMIT 1) WHERE x > 0
    UNION ALL SELECT sum(x) FROM t WHERE x > 0 LIMIT 1") = some (some .may) := by decide +kernel

/-- A materialized UNION reads its failing right aggregate. An EXCEPT with an empty
left side skips the right aggregate even when its ending depends on the input order. -/
example : readiness large (sql "SELECT 0 UNION SELECT sum(x) FROM t") =
    some (some (.overflow false)) ∧
    readiness mixed (sql "SELECT 0 WHERE 0 EXCEPT SELECT sum(x) FROM t") =
      some (some .done) := by decide +kernel

/-- A longer materialization reads the final SUM after two successful terms. An
empty EXCEPT prefix skips a SUM whose ending varies and still reaches the final row. -/
example : readiness large (sql "SELECT 0 UNION SELECT 1 UNION SELECT sum(x) FROM t") =
    some (some (.overflow false)) ∧
    readiness mixed (sql "SELECT 0 WHERE 0 EXCEPT SELECT sum(x) FROM t UNION SELECT 2") =
      some (some .done) := by decide +kernel

/-- An unbound final window is read after the two UNION inputs have been materialized.
A successful prefix lets the type mismatch reach the root. -/
example : readiness small ((sql "SELECT 0 UNION SELECT 1 UNION SELECT 2 LIMIT ?") .null)
    [.null] = some (some .mismatch) := by decide +kernel

/-- A ready derived operand has a ranking even when its cut selects different rows.
A UNION must materialize the failing right aggregate for every such choice. -/
example : readiness large (sql r"SELECT x FROM (SELECT x FROM t LIMIT 1)
    UNION SELECT sum(x) FROM t") = some (some (.overflow false)) := by decide +kernel

/-- A join with two derived sources still observes a choice-dependent SUM. The
first query has the SUM in a child and the second query has the SUM in the parent. -/
example : readiness mixed (sql r"SELECT d.v FROM (SELECT sum(x) AS v FROM t) d
    JOIN (SELECT 1) e ON 1") = some (some .may) ∧
    readiness mixed (sql r"SELECT sum(a.x) FROM (SELECT x FROM t) a
      JOIN (SELECT 1) e ON 1") = some (some .may) := by decide +kernel

end NestedReadinessCases
