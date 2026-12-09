import Belay
import Belay.Sqlite.Model.Finders

set_option sql.check false
set_option doc.verso true

namespace ExpressionFinderCases

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Resolved

/-- Two ties give different first rows. The enclosing scan repeats its first key. -/
private def db : Database := db! r"CREATE TABLE t(g INTEGER,v INTEGER);
  INSERT INTO t VALUES (1,9),(1,3),(2,5),(2,4);
  CREATE TABLE o(g INTEGER); INSERT INTO o VALUES (1),(2),(1);"

/-- Resolve a statement, search for one group of rows, and check the returned
certificate again. A resolution or link failure gives no outcome. -/
private def searchRows (script : Script) (wanted : List (List Value)) (limit : Nat)
    (database : Database) : Option (Certificates.SearchOutcome Bool) := do
  let (st, ps) ← script.statements.head?
  let (.query q subs, _) ← (resolveStatement runContext (database.raw.connection {}).resolveState
    st).toOption | none
  let p ← q.linkReaders? subs
  let ctx := statementContext 0 {} ps database.raw subs
  let rank := [Bags.Bag.ofList wanted]
  return match p.findCertificate ctx database.raw none rank limit with
    | .found c => .found (p.check ctx database.raw none c rank)
    | .exhausted => .exhausted
    | .stoppedAtLimit => .stoppedAtLimit

/-- Search for one integer per row in the scalar and membership cases. -/
private def search (script : Script) (wanted : List Int) (limit : Nat)
    (database : Database := db) : Option (Certificates.SearchOutcome Bool) :=
  searchRows script (wanted.map fun n => [Value.integer n]) limit database

/-- The first check finds 9. A later check finds the tied 3. No proposal gives 5. -/
example :
    let s := sql "SELECT (SELECT v FROM t ORDER BY g)"
    search s [9] 1 = some (.found true) ∧ search s [3] 1 = some .stoppedAtLimit ∧
    search s [3] 16 = some (.found true) ∧ search s [5] 16 = some .exhausted := by
  decide +kernel

/-- A structural tie choice puts 3 inside the membership window. -/
example : search (sql "SELECT 3 IN (SELECT v FROM t ORDER BY g LIMIT 1)") [1] 16 =
    some (.found true) := by decide +kernel

/-- Both distinct keys change their scalar picks. The repeated key keeps its choice. -/
example : search (sql "SELECT (SELECT v FROM t WHERE t.g=o.g ORDER BY t.g) FROM o") [3,4,3] 64 =
    some (.found true) := by decide +kernel

/-- The expression finder must select the tied 4 before it proposes picks for the compound.
The compound can then select 4 from its second term. Its sample selects 0. -/
example :
    let s := sql r"SELECT (SELECT 0 UNION ALL SELECT
      (SELECT t.v FROM t WHERE t.g=o.g ORDER BY t.g)) FROM o WHERE o.g=2"
    search s [4] 16 = some (.found true) := by decide +kernel

/-- The first root choice supplies 1 for d.g. The sample for m supplies 2, so the filter
hides the inner scalar. The root choice with d.g = 2 exposes that scalar. After it picks 3,
the finder must try the taller key for d.g = 1 again. A choice with m.g = 1 then gives 103. -/
example :
    let s := sql r"SELECT 100*d.g +
      (SELECT (SELECT v FROM t ORDER BY g) FROM (SELECT 3-g AS g FROM o LIMIT 1) AS m
       WHERE m.g=d.g) FROM (SELECT g FROM o LIMIT 1) AS d"
    search s [103] 128 = some (.found true) := by decide +kernel

/-- Each of the three enclosing keys can select either 9 or 3. -/
private def threeKeys : Database := db! r"CREATE TABLE t(g INTEGER,v INTEGER);
  INSERT INTO t VALUES (1,9),(1,3),(2,9),(2,3),(3,9),(3,3);
  CREATE TABLE o(g INTEGER); INSERT INTO o VALUES (1),(2),(3);"

/-- The expression finder exhausts three independent keys after the sample and 27 tables.
Each key can use its default or one of two explicit picks. No choice gives 5. -/
example :
    let s := sql "SELECT (SELECT v FROM t WHERE t.g=o.g ORDER BY t.g) FROM o"
    search s [5,5,5] 27 threeKeys = some .stoppedAtLimit ∧
    search s [5,5,5] 28 threeKeys = some .exhausted := by decide +kernel

/-- The expression finder decodes the second column through a scalar read. It also follows
a chain where the derived source exposes only its second column. Both checks use six rows. -/
example :
    let db := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2),(3),(4),(5),(6);
      CREATE TABLE o(g INTEGER); INSERT INTO o VALUES (1);"
    let wanted := [[Value.integer 1, .text "6,5,4,3,2,1".toUTF8.toList]]
    let direct := sql "SELECT o.g,(SELECT group_concat(x) FROM t) FROM o"
    let chain := sql r"SELECT g,(SELECT s FROM
      (SELECT 0 AS unused,(SELECT group_concat(x) FROM t) AS s)) FROM o"
    searchRows direct wanted 3 db = some (.found true) ∧
    searchRows chain wanted 8 db = some (.found true) := by decide +kernel

/-- The expression finder enumerates the hidden aggregate order until the filter passes. -/
example :
    let db := db! "CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2);"
    let script := sql "SELECT 1 WHERE (SELECT group_concat(x) FROM t)='2,1'"
    search script [1] 3 db = some .stoppedAtLimit ∧
    search script [1] 4 db = some (.found true) := by decide +kernel

end ExpressionFinderCases
