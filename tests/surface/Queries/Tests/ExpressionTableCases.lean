import Belay

set_option sql.check false
set_option doc.verso true

namespace ExpressionTableCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Resolved

/-- Two tie groups and a repeated outer key exercise the statement-wide table. -/
private def db : Database := db! r"
  CREATE TABLE t(g INTEGER,v INTEGER);
  INSERT INTO t VALUES (1,9),(1,3),(2,5),(2,4);
  CREATE TABLE o(g INTEGER);
  INSERT INTO o VALUES (1),(2),(1);"

/-- Select the scalar row, with the unit choice for membership and existence readers. -/
private def pick (row : Option (List Value)) : (r : ExpressionReader) → r.Pick
  | .scalar => row
  | .membership | .existence => ()

/-- Run choices for the first descriptor. Each pair supplies one key and its scalar row. -/
private def observe (script : Script)
    (choices : List (Option (List Value) × Option (List Value)) := [])
    (ties : List (List Record) := []) : Option (Bool × List (List Value) × RunEnd) := do
  let (stmt, params) ← script.statements.head?
  let (.query q subs, _) ← (resolveStatement runContext (db.raw.connection {}).resolveState
    stmt).toOption | none
  let p ← q.linkReaders? subs
  if h : 0 < p.expansion.bodies.length then
    let i : Fin p.expansion.bodies.length := ⟨0,h⟩
    let b := p.expansion.bodies[i]
    let entries : ExpressionTable p := choices.map fun (cells, row) =>
      ⟨i, cells, (({ ties }, CompoundChoices.sample _), b.children.sample, ()), pick row b.reader⟩
    let c : p.Cert := (p.tree.sample, entries)
    let ctx := { EvalContext.plain 0 with parameters := params }
    let r ← p.run ctx db.raw none c
    return (decide (p.Valid ctx db.raw none c), r.groups.flatten, r.ending)
  else none

/-- One integer cell for a key or a scalar choice. -/
private def row (n : Int) : List Value := [.integer n]

/-- The default and both explicit first-group rows are valid scalar choices. -/
example :
    let s := sql "SELECT (SELECT v FROM t ORDER BY g)"
    observe s = some (true, [row 9], .done) ∧
    observe s [(none, some (row 9))] = some (true, [row 9], .done) ∧
    observe s [(none, some (row 3))] = some (true, [row 3], .done) := by decide +kernel

/-- The same independent entry supplies the first row for all three outer rows. -/
example : observe (sql "SELECT (SELECT v FROM t ORDER BY g) FROM o") [(none, some (row 3))] =
    some (true, [row 3, row 3, row 3], .done) := by decide +kernel

/-- {name}`ExpressionRoot.check` accepts both first-group choices. A later-group pick fails even
when the requested output agrees with the rows of that invalid certificate. -/
example :
    let s := sql "SELECT (SELECT v FROM t ORDER BY g)"
    (do
      let (st, _) ← s.statements.head?
      let (.query q subs, _) ← (resolveStatement runContext (db.raw.connection {}).resolveState
        st).toOption | none
      let p ← q.linkReaders? subs
      if h : 0 < p.expansion.bodies.length then
        let i := (⟨0,h⟩ : Fin p.expansion.bodies.length)
        let b := p.expansion.bodies[i]
        let check := fun n =>
          let e : ExpressionEntry p := ⟨i, none, b.tree.sample, pick (some (row n)) b.reader⟩
          p.check (.plain 0) db.raw none (p.tree.sample, [e]) [Bags.Bag.ofList [row n]]
        return (check 9, check 3, check 5)
      else none) = some (true, true, false) := by decide +kernel

/-- A later group, an absent pick, a spurious prefix and a duplicate key fail validation. -/
example :
    let s := sql "SELECT (SELECT v FROM t ORDER BY g)"
    let first := (none, some (row 9))
    (observe s [(none, some (row 5))]).map Prod.fst = some false ∧
    (observe s [(none, none)]).map Prod.fst = some false ∧
    (observe s [(some [], some (row 9))]).map Prod.fst = some false ∧
    (observe s [first, first]).map Prod.fst = some false := by decide +kernel

/-- The repeated outer key reads the same choice twice. An unread key still needs a valid pick. -/
example :
    let s := sql "SELECT (SELECT v FROM t WHERE t.g=o.g ORDER BY t.g) FROM o"
    let choices := [(some (row 1), some (row 3)), (some (row 2), some (row 4))]
    observe s choices = some (true, [row 3, row 4, row 3], .done) ∧
    (observe s ((some (row 7), some (row 9)) :: choices)).map Prod.fst = some false ∧
    observe s ((some (row 7), none) :: choices) =
      some (true, [row 3, row 4, row 3], .done) := by decide +kernel

/-- IN reads the row that the window keeps. Reversing the full tie changes membership.
An incomplete tie arrangement fails the structural certificate check. -/
example :
    let s := sql "SELECT 3 IN (SELECT v FROM t ORDER BY g LIMIT 1)"
    observe s = some (true, [row 0], .done) ∧
    observe s [(none, none)] [[(row 3, row 1), (row 9, row 1)]] =
      some (true, [row 1], .done) ∧
    (observe s [(none, none)] [[(row 3, row 1)]]).map Prod.fst = some false := by decide +kernel

/-- Canonicalization skips empty leading groups. Moving a selected duplicate moves one copy. -/
example : scalarPickValid [[], [row 9, row 3, row 3], [row 5]] (some (row 3)) ∧
    selectFirst [row 9, row 3, row 3, row 5] (some (row 3)) =
      [row 3, row 9, row 3, row 5] := by decide +kernel

/-- Both nesting directions and a compound term consume the indexed depth at each descent. -/
example :
    observe (sql "SELECT (SELECT v FROM (SELECT v FROM t ORDER BY g LIMIT 1))") =
      some (true, [row 9], .done) ∧
    observe (sql "SELECT v FROM (SELECT (SELECT v FROM t ORDER BY g) AS v)") =
      some (true, [row 9], .done) ∧
    observe (sql "SELECT 1 UNION ALL SELECT (SELECT v FROM t ORDER BY g)") =
      some (true, [row 1, row 9], .done) := by decide +kernel

/-- Compare the raw statement lookup with the selected lookup on the same SQL and bindings. -/
private def lookups (s : Script) (depth : Nat) : Option (SubqueryRun × SubqueryRun) := do
  let (st, ps) ← s.statements.head?
  let conn := db.raw.connection {}
  let (.query q subs, _) ← (resolveStatement runContext conn.resolveState st).toOption | none
  let [.scalar (.subquery i)] := q.columns | none
  let p ← q.linkReaders? subs
  let base := { EvalContext.plain 0 with parameters := ps }
  let raw := subqueryContext 0 {} ps db.raw subs none depth
  let selected := p.withTable base db.raw none [] depth
  return (raw.subqueries i [], selected.subqueries i [])

/-- An unbound window has no rows. The default and explicit absent pick agree, both when
the filter skips the scalar and when the scalar reads the softened failure.
{name}`ExpressionReader.ValidPick` rejects a supplied NULL row in the empty result. -/
example :
    let skipped := (sql "SELECT (SELECT 1 LIMIT ?) WHERE 0") .null
    let reached := (sql "SELECT (SELECT 1 LIMIT ?)") .null
    observe skipped = some (true, [], .done) ∧
    observe skipped [(none, none)] = some (true, [], .done) ∧
    (observe skipped [(none, some [.null])]).map Prod.fst = some false ∧
    observe reached = some (true, [[.null]], .may) ∧
    observe reached [(none, none)] = some (true, [[.null]], .may) := by
  dsimp only
  repeat' constructor <;> decide +kernel

/-- The raw context used by writes retains the uncertain head. Only the table selects it. -/
example :
    ((lookups (sql "SELECT (SELECT v FROM t ORDER BY g)") 1).map fun (a,b) =>
      (a.rows == b.rows && !a.firstCertain && b.firstCertain)) = some true := by
  decide +kernel

/-- The raw and selected readers both charge an expression edge, then a derived source, then
the scalar in that source. At depth two the raw lookup gives NULL. The table lookup has
too few levels for the body, so it supplies no rows. At depth three both give seven. -/
example :
    let s := sql "SELECT (SELECT v FROM (SELECT (SELECT 7) AS v))"
    let rows := fun n => (lookups s n).map fun (a,b) => (a.rows, b.rows)
    rows 0 = some ([], []) ∧ rows 1 = some ([], []) ∧
    rows 2 = some ([[.null]], []) ∧
    rows 3 = some ([row 7], [row 7]) ∧ rows 4 = rows 3 := by decide +kernel

/-- The scan order overflows before the final negative value. The ordinary source has one row. -/
private def overflowDb : Database := db! r"
  CREATE TABLE t(x INTEGER);
  INSERT INTO t VALUES (9223372036854775807),(1),(-1);
  CREATE TABLE u(x INTEGER);
  INSERT INTO u VALUES (1);"

/-- Compare the selected middle read and outer statement on the same bound input. -/
private def zeroRun (s : Script) :
    Option (Bool × Fault × RunEnd × List (List Value) × RunEnd) := do
  let (st, ps) ← s.statements.head?
  let conn := overflowDb.raw.connection {}
  let (.query q subs, _) ← (resolveStatement runContext conn.resolveState st).toOption | none
  let p ← q.linkReaders? subs
  let [.scalar (.subquery i)] := q.columns | none
  let base := { EvalContext.plain 0 with parameters := ps }
  let ctx := p.withTable base overflowDb.raw none [] subs.length
  let b ← p.expansion.bodies.find? (fun (b : ExpressionBody) => b.index == i)
  let lower := p.levels base overflowDb.raw none [] (subs.length - 1)
  let body ← b.run lower overflowDb.raw none (b.cells []) b.tree.sample
  let read := ctx.subqueries i []
  guard (body.valid && read.rows.isEmpty && body.groups.flatten.isEmpty &&
    body.ending == read.ending)
  let ran ← p.run base overflowDb.raw none p.sample
  return (body.hasRanking, read.fault, read.ending, ran.groups.flatten, ran.ending)

/-- The derived-source skip suppresses the failed result expression. The scalar gets NULL. -/
example : (zeroRun (sql "SELECT (SELECT (SELECT sum(x) FROM t) FROM (SELECT 1) LIMIT 0)") ==
    some (true, .none, .done, [[.null]], .done)) = true := by decide +kernel

/-- An ordinary table source keeps the possible failure of the result expression under LIMIT 0. -/
example : (zeroRun (sql "SELECT (SELECT (SELECT sum(x) FROM t) FROM u LIMIT 0)") ==
    some (false, .may, .may, [[.null]], .may)) = true := by decide +kernel

end ExpressionTableCases
