import Belay
set_option sql.check false
set_option doc.verso true
namespace ExpressionReadinessCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Resolved

/-- The order of t permits overflow or success. Every order of w overflows. -/
private def db : Database := db! r"
  CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (9223372036854775807),(-1),(1);
  CREATE TABLE w(x INTEGER); INSERT INTO w VALUES (9223372036854775807),(1);
  CREATE TABLE u(g INTEGER); INSERT INTO u VALUES (1),(2),(1);"

/-- Resolve and link the statement and retain its statement context for both checks. -/
private def linked (s : Script) : Option ((q : Query) × (ExpressionRoot q × EvalContext)) := do
  let (st, ps) ← s.statements.head?
  let (.query q subs, _) ← (resolveStatement runContext (db.raw.connection {}).resolveState
    st).toOption | none
  let p ← q.linkReaders? subs
  return ⟨q, p, statementContext 0 {} ps db.raw subs none⟩

/-- Inspect the all-rows test and ending of a linked statement with its bindings. -/
private def observe (s : Script) : Option (Bool × Option RunEnd) := do
  let ⟨_, p, ctx⟩ ← linked s
  return (p.totalReads ctx db.raw none, p.readiness ctx db.raw none)

/-- The structural readiness test refuses the two order-dependent sums. The two scalar wrappers
keep their successful sample and have no definite conclusion over all tables. -/
example :
    observe ((sql "SELECT sum(x) FROM t")) =
      some (true, some .may) ∧
    observe ((sql "SELECT s FROM (SELECT sum(x) AS s FROM t)")) =
      some (true, some .may) ∧
    observe ((sql "SELECT (SELECT s FROM (SELECT sum(x) AS s FROM t))")) =
      some (false, none) ∧
    observe ((sql "SELECT (SELECT sum(x) FROM t)")) =
      some (false, none) := by
  repeat' constructor <;> decide +kernel

/-- The plain sum always overflows. A scalar softens that fault under a zero limit.
A zero limit with a derived source skips the failing reader and the derived error. -/
example :
    observe ((sql "SELECT sum(x) FROM w")) =
      some (true, some (.overflow false)) ∧
    observe ((sql "SELECT (SELECT sum(x) FROM w) LIMIT 0")) =
      some (false, some .may) ∧
    observe ((sql "SELECT (SELECT sum(x) FROM w) FROM (SELECT sum(x) FROM w) LIMIT 0")) =
      some (false, some .done) := by
  repeat' constructor <;> decide +kernel

/-- The fixed-cell read uses structural readiness. A false filter skips a failing JSON call.
A true filter reaches it, and its fault reaches the parent only as a possible fault. -/
example :
    observe ((sql "SELECT (SELECT json_extract('bad','$') FROM u WHERE 0)")) =
      some (true, some .done) ∧
    observe ((sql "SELECT (SELECT json_extract('bad','$') FROM u WHERE 1)")) =
      some (false, some .may) ∧
    observe ((sql "SELECT (SELECT json_extract('bad','$'))")) =
      some (false, some .may) := by
  repeat' constructor <;> decide +kernel

/-- The direct compound fills its window before the unsafe term. An empty first term demands
the overflowing sum. A skipped term without a ranked scalar keeps the fallback. -/
example :
    observe ((sql "SELECT 7 UNION ALL SELECT sum(x) FROM w LIMIT 1")) =
      some (true, some .done) ∧
    observe ((sql "SELECT 7 WHERE 0 UNION ALL SELECT sum(x) FROM w LIMIT 1")) =
      some (true, some (.overflow false)) ∧
    observe ((sql "SELECT 7 UNION ALL SELECT (SELECT 1 LIMIT ?) LIMIT 1") .null) =
      some (false, none) := by
  repeat' constructor <;> decide +kernel

/-- At two levels a correlated leaf reads the padded outer key. Every valid table succeeds.
An independent concatenation also succeeds when the text can vary. A structural child of
a scalar is outside these leaf rules. -/
example :
    observe ((sql "SELECT (SELECT (SELECT x FROM t WHERE u.g=t.x)) FROM u")) =
      some (true, some .done) ∧
    observe ((sql "SELECT (SELECT group_concat(x) FROM t)")) =
      some (true, some .done) ∧
    observe ((sql "SELECT (SELECT v FROM (SELECT 1 AS v))")) =
      some (false, none) := by
  repeat' constructor <;> decide +kernel

/-- The inner filter reads an enclosing cell across two expression edges. -/
private def nested := ((linked
  (sql "SELECT (SELECT (SELECT x FROM t WHERE u.g=t.x)) FROM u")).get (by decide +kernel)).2

/-- For every valid certificate on these rows the correlated query ends successfully and
its ranking satisfies the root meaning. Apply both readiness laws before soundness. -/
example (c : nested.1.Cert) (valid : nested.1.Valid nested.2 db.raw none c) :
    ∃ r, nested.1.run nested.2 db.raw none c = some r ∧ r.ending = .done ∧
      nested.1.meaning nested.2 db.raw none r.ranked := by
  obtain ⟨r, ran, done_, ranked⟩ := nested.1.readiness_run nested.2 db.raw none
    (e := .done) (by decide +kernel) (by decide) c valid
  have safe := nested.1.readsSucceed_of_total nested.2 db.raw none (by decide +kernel) c.2 valid.1
  exact ⟨r, ran, done_, nested.1.sound nested.2 db.raw none c valid safe ran (ranked rfl)⟩

end ExpressionReadinessCases
