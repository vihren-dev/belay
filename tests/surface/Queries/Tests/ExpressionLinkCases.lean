import Belay

set_option sql.check false
set_option doc.verso true

/-! Check the expression linker on resolved SQL and on malformed index graphs. -/

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Resolved

namespace ExpressionLinkCases

/-- Tables with the same column name test local and enclosing column references. -/
private def db : Database := db! r"
  CREATE TABLE t(g INTEGER,v INTEGER);
  CREATE TABLE o(g INTEGER);"

/-- Report each reachable reader's index, kind and first enclosing cell.
Use an empty list of shapes for a statement that has no expression read. -/
private def shapes (s : Script) : Option (List (Nat × ExpressionReader × Option Nat)) := do
  let (st, _) ← s.statements.head?
  let (.query q subs, _) ← (resolveStatement runContext (db.raw.connection {}).resolveState
    st).toOption | none
  let root ← q.linkReaders? subs
  return root.expansion.bodies.map fun b => (b.index, b.reader, b.lowest)

/-- The inner table shadows the enclosing column. -/
example : shapes (sql r"SELECT (SELECT g FROM t) FROM o") =
    some [(0, .scalar, none)] := by decide +kernel

/-- A grandparent read in one compound term makes the enclosing scalar correlated. -/
example : shapes (sql r"SELECT (SELECT 0 UNION ALL SELECT o.g) FROM o") =
    some [(0, .scalar, some 0)] := by decide +kernel

/-- Instances of the same CTE keep independent expression indices. -/
example : ((shapes (sql r"WITH d AS (SELECT (SELECT v FROM t) AS v)
  SELECT a.v,b.v FROM d a,d b")).map List.length) = some 2 := by decide +kernel

/-- A test block with one result column for checking raw index graphs. -/
private def block (e : Expr) := Query.simple [] none [.scalar e] ["x"]

/-- Two scalar nodes at the same index share one descriptor. -/
example : (((block (.coalesce (.subquery 0) (.subquery 0))).linkReaders?
    [block (.literal .null)]).map (·.expansion.bodies.length)) = some 1 := by decide +kernel

/-- The IN operand and its candidate query use different reader kinds. EXISTS can inspect a
multi-column result. The scalar and membership readers each require one column. -/
example :
    let leaf := block (.literal .null)
    let pair := Query.simple [] none [.scalar (.literal .null), .scalar (.literal .null)] ["x","y"]
    let q := block (.inQuery (.subquery 0) 1 none .binary false)
    (q.linkReaders? [leaf, leaf]).map (fun p => p.expansion.bodies.map (·.reader)) =
      some [.scalar, .membership] ∧
    ((block (.exists 0)).linkReaders? [pair]).isSome ∧
    ((block (.subquery 0)).linkReaders? [pair]).isNone ∧
    (q.linkReaders? [leaf, pair]).isNone := by decide +kernel

/-- The linker declines a reader in a join condition, including in a reachable body.
Rows rejected by the join do not reach the block fault check. -/
example :
    let leaf := block (.literal 1)
    let joined := { leaf with sources := [⟨.inner, .table 0, some (.subquery 0)⟩] }
    (joined.linkReaders? [leaf]).isNone ∧
      ((block (.exists 1)).linkReaders? [leaf, joined]).isNone := by decide +kernel

/-- The table run reads the scalar that selects the representative, even when the
resolved block names it only in its deciding aggregate. A failed scalar clears the ranking. -/
example :
    let parent := { block (.column 0) with
      sources := [.first 0], aggregate := true, deciding := some (.max (.subquery 0) .binary) }
    let body := { block (.arithmetic .subtract (.literal 0) (.column 0)) with outer := 1 }
    let data := (db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2);").raw
    let probe := fun child => do
      let p ← parent.linkReaders? [child]
      let r ← p.run (statementContext 0 {} [.null] data [child]) data none p.sample
      return (p.expansion.bodies.length, r.hasRanking, r.groups.flatten)
    probe body = some (1, true, [[1]]) ∧
      probe { body with limitParameter := some 1 } = some (1, false, [[2]]) := by decide +kernel

/-- A dangling index and a cycle both fail the bounded link. -/
example : ((block (.exists 1)).linkReaders? [block (.literal .null)]).isNone ∧
    ((block (.exists 0)).linkReaders? [block (.exists 0)]).isNone := by decide +kernel

/-- One edge needs one unit of depth. A leaf still expands with no depth left. -/
example : ((block (.exists 0)).expandReaders? [block (.literal .null)] 0).isNone ∧
    ((block (.exists 0)).expandReaders? [block (.literal .null)] 1).isSome := by decide +kernel

/-- A correlated key keeps even unread enclosing cells, pads a short row with NULL,
and discards excess cells. An independent reader has only its index as key. -/
example :
    let b : ExpressionBody := ⟨0, .scalar, { block (.column 0) with outer := 2 }, .nil, some 0, 0⟩
    b.cells [.integer 1] = some [.integer 1, .null] ∧
    b.cells [.integer 1, .integer 2, .integer 3] = some [.integer 1, .integer 2] ∧
    ({ b with lowest := none } : ExpressionBody).cells [.integer 1] = none := by decide +kernel

end ExpressionLinkCases
