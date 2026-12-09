import Belay

set_option doc.verso true
set_option sql.check false

/-! Check that INSERT, UPDATE, DELETE and the DELETE compiler retain their subquery boundaries. -/

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

namespace SubqueryWriteChoices

/-- Two first-group values make a scalar choice visible. The target starts with one row. -/
private def db : Database := db! r"
  CREATE TABLE t(g INTEGER,v INTEGER);
  INSERT INTO t VALUES(1,9),(1,3),(2,5),(2,4);
  CREATE TABLE w(z INTEGER);
  INSERT INTO w VALUES(1);"

/-- Read the output and target rows of a completed write. A refusal has no successor. -/
private def outcome (script : Script) : Option (Output × List (List Value)) := do
  let (st, ps) ← script.statements.head?
  let .continued out next _ := runScriptStep runContext (some fun _ => 0) 0
    (db.raw.connection {}) st ps | none
  let (_, t) ← next.state.database.tableNamed (name! "w")
  return (out, t.rows.map (·.values))

/-- INSERT SELECT productions refuses the cut tie and executes the unique-value control. -/
example :
    outcome (sql r"INSERT INTO w SELECT (SELECT v FROM t ORDER BY g)") = none ∧
    outcome (sql r"INSERT INTO w SELECT (SELECT v FROM t WHERE v=9)") =
      some (.done 1, [[.integer 1], [.integer 9]]) := by decide +kernel

/-- INSERT cell readiness refuses the cut tie and executes the unique-value control. -/
example :
    outcome (sql r"INSERT INTO w VALUES((SELECT v FROM t ORDER BY g))") = none ∧
    outcome (sql r"INSERT INTO w VALUES((SELECT v FROM t WHERE v=9))") =
      some (.done 1, [[.integer 1], [.integer 9]]) := by decide +kernel

/-- UPDATE assignment readiness refuses the cut tie and executes the unique-value control. -/
example :
    outcome (sql r"UPDATE w SET z=(SELECT v FROM t ORDER BY g)") = none ∧
    outcome (sql r"UPDATE w SET z=(SELECT v FROM t WHERE v=9)") =
      some (.done 1, [[.integer 9]]) := by decide +kernel

/-- DELETE filter readiness refuses the cut tie and executes the unique-value control. -/
example :
    outcome (sql r"DELETE FROM w WHERE z IN (SELECT v FROM t ORDER BY g LIMIT 1)") = none ∧
    outcome (sql r"DELETE FROM w WHERE z IN (SELECT v FROM t WHERE v=9)") =
      some (.done 0, [[.integer 1]]) := by decide +kernel

/-- UPDATE skips an uncertain assignment on an empty selection and keeps the existing row. -/
example : outcome (sql r"UPDATE w SET z=(SELECT v FROM t ORDER BY g) WHERE 0") =
    some (.done 0, [[.integer 1]]) := by decide +kernel

/-- INSERT refuses a derived source whose cut can change its second column. -/
example : outcome (sql r"INSERT INTO w SELECT v FROM (SELECT g,v FROM t ORDER BY g LIMIT 1)") =
    none := by decide +kernel

/-- The compiler declines either subquery predicate and compiles the plain DELETE. -/
example :
    ((sql r"DELETE FROM w WHERE z IN (SELECT v FROM t ORDER BY g LIMIT 1)").compileLastOutput?
      db).isNone ∧
    ((sql r"DELETE FROM w WHERE z IN (SELECT v FROM t WHERE v=9)").compileLastOutput?
      db).isNone ∧
    ((sql r"DELETE FROM w WHERE z=9").compileLastOutput? db).isSome := by decide +kernel

end SubqueryWriteChoices
