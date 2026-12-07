import Belay

set_option sql.check false
set_option doc.verso true

namespace ExpressionDispatchCases

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- Two tied groups and a repeated outer key exercise scalar and membership observations. -/
private def db : Database := db! r"CREATE TABLE t(g INTEGER,v INTEGER);
  INSERT INTO t VALUES (1,9),(1,3),(2,5),(2,4);
  CREATE TABLE o(g INTEGER); INSERT INTO o VALUES (1),(2),(1);"

/-- The public runner refuses an input when the statement ends with an unmodeled output. -/
private def refused (db : Database) (s : Script) : Bool :=
  (s.outputOn db).any (· matches .unmodeled _)

/-- Test the public permitted constructor with a specified bag of result rows. -/
private def permitted (db : Database) (s : Script) (rows : List (List Value)) : Bool :=
  s.outputOn db == some (.permitted [Bags.Bag.ofList rows])

/-- The public scalar and cut membership refuse a raw scan with different leading cells. -/
example :
    refused db (sql r"SELECT (SELECT v FROM t LIMIT 1)") ∧
    refused db (sql r"SELECT (SELECT v FROM t ORDER BY g)") ∧
    refused db (sql r"SELECT 3 IN (SELECT v FROM t ORDER BY g LIMIT 1)") := by
  decide +kernel

/-- The correlated projection, membership, filter and sort keep their scan refusal. -/
example :
    refused db (sql r"SELECT g,(SELECT v FROM t WHERE t.g=o.g ORDER BY t.g) FROM o") ∧
    refused db (sql r"SELECT g,3 IN (SELECT v FROM t WHERE t.g=o.g ORDER BY t.g LIMIT 1) FROM o") ∧
    refused db (sql r"SELECT g FROM o WHERE (SELECT v FROM t WHERE t.g=o.g ORDER BY t.g)<4") ∧
    refused db (sql r"SELECT g FROM o ORDER BY (SELECT v FROM t WHERE t.g=o.g ORDER BY t.g)") := by
  decide +kernel

/-- The direct grouping and HAVING forms stop in resolution. The aggregate operand stays refused. -/
example :
    refused db (sql r"SELECT count(*) FROM o GROUP BY (SELECT v FROM t WHERE t.g=o.g ORDER BY t.g)<4
      ORDER BY count(*)") ∧
    refused db (sql r"SELECT count(*) FROM o GROUP BY g HAVING (SELECT v FROM t WHERE t.g=o.g ORDER
      BY t.g)<4") ∧
    refused db (sql r"SELECT sum((SELECT v FROM t WHERE t.g=o.g ORDER BY t.g)) FROM o") := by
  decide +kernel

/-- An ordinal grouping key and an aggregate slot in HAVING still demand the varying scalar. -/
example :
    refused db (sql r"SELECT (SELECT v FROM t WHERE t.g=o.g ORDER BY t.g)<4,count(*) FROM o GROUP BY
      1 ORDER BY 1") ∧
    refused db (sql r"SELECT count(*) FROM o HAVING min((SELECT v FROM t WHERE t.g=o.g ORDER BY
      t.g))<4") := by
  decide +kernel

/-- An uncut membership and an existence test observe fixed values on the same scan. -/
example : (sql "SELECT 3 IN (SELECT v FROM t),EXISTS(SELECT v FROM t LIMIT 1)").outputOn db =
    some (Output.bag [[.integer 1, .integer 1]]) := by decide +kernel

/-- The scan order changes the concatenation. Reading that scalar directly or through
a predicate exposes the choice. -/
example :
    let t := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2);"
    permitted t (sql "SELECT (SELECT group_concat(x) FROM t)") [[.text "1,2".toUTF8.toList]] ∧
    permitted t (sql "SELECT 1 WHERE (SELECT group_concat(x) FROM t)='1,2'") [[.integer 1]] := by
  decide +kernel

/-- The aggregate in the root can observe input order even if its reader is fixed. -/
example :
    let v := Value.text "9,3,5,4".toUTF8.toList
    permitted db (sql "SELECT group_concat(v) FROM t WHERE EXISTS(SELECT 1)") [[v]] ∧
    permitted db (sql "SELECT group_concat(v),(SELECT 1) FROM t GROUP BY 2") [[v,.integer 1]] := by
  decide +kernel

/-- The spelling allowance checks the projected column and the available spellings.
A filter or a second distinct class can change the scalar head. -/
example :
    let d := db! r"CREATE TABLE t(x TEXT COLLATE NOCASE); INSERT INTO t VALUES ('a'),('A');"
    let e := db! r"CREATE TABLE t(x TEXT COLLATE NOCASE,k INTEGER);
      INSERT INTO t VALUES ('a',2),('A',1),('b',3);"
    permitted d (sql "SELECT (SELECT DISTINCT x FROM t)") [[.text "a".toUTF8.toList]] ∧
    refused e (sql "SELECT (SELECT DISTINCT x FROM t WHERE k>0)") ∧
    refused e (sql "SELECT (SELECT DISTINCT x FROM t)") := by
  decide +kernel

/-- A fixed scalar in the root DISTINCT admits one sample for the spelling of each name. -/
example :
    let d := db! r"CREATE TABLE t(c TEXT COLLATE NOCASE);
      INSERT INTO t VALUES ('acme'),('ACME'),('beta'),('Beta'),('a'),('A');"
    permitted d (sql "SELECT DISTINCT c,(SELECT 1) FROM t")
      (["a","acme","beta"].map fun v => [.text v.toUTF8.toList,.integer 1]) := by
  decide +kernel

/-- A possible overflow under a scalar prevents both the wrapped sum and its zero window
from making an exact claim. A softened JSON fault stays refused for scalar and EXISTS. -/
example :
    let m := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (9223372036854775807),(-1),(1);"
    refused m (sql "SELECT (SELECT sum(x) FROM t)") ∧
    refused m (sql "SELECT (SELECT sum(x) FROM t) LIMIT 0") ∧
    refused m (sql "SELECT EXISTS(SELECT sum(x) FROM t)") ∧
    refused db (sql "SELECT (SELECT json_extract('bad','$'))") ∧
    refused db (sql "SELECT EXISTS(SELECT json_extract('bad','$'))") := by
  decide +kernel

/-- A varying scalar in WHERE can either admit overflowing inputs or remove them all. -/
example :
    let d := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2);
      CREATE TABLE u(x INTEGER); INSERT INTO u VALUES (9223372036854775807),(1);"
    refused d (sql "SELECT sum(x) FROM u WHERE (SELECT group_concat(x) FROM t)='1,2'") := by
  decide +kernel

/-- The two scalar orderings both fail the predicate. The public sample has an empty bag. -/
example :
    let t := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2);"
    (sql "SELECT 1 WHERE (SELECT group_concat(x) FROM t)='never'").outputOn t =
      some (.permitted []) := by decide +kernel

/-- A scalar DISTINCT on the initial table reads the same sample on any two current
databases. The agreement law uses the initial table for the body and no table for the root. -/
example (a b : Model.Database) (initial : Option Model.Database) (pos : Nat) :
    let q := Resolved.Query.selectOneWhere (.subquery 0)
    let body := { Resolved.Query.simple [⟨.inner, .initialTable pos, none⟩] none
      [.scalar (.column 0)] ["x"] with distinct := some [.nocase] }
    q.permittedOn 0 {} [] a [body] initial = q.permittedOn 0 {} [] b [body] initial := by
  dsimp only
  apply Resolved.Query.permittedOn_agrees
  · exact Resolved.Query.Agrees.of_noCurrent _ _ _ _ rfl
  · intro other member
    cases List.mem_singleton.mp member
    exact Resolved.Query.Agrees.of_noCurrent _ _ _ _ rfl

end ExpressionDispatchCases
