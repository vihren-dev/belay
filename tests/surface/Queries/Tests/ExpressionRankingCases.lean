import Belay

set_option sql.check false
set_option doc.verso true

namespace ExpressionRankingCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Resolved

/-- Two rows overflow a sum in every order. The three rows admit both endings.
The one row of u supplies the self-join in the discarded aggregate projection. -/
private def db : Database := db! r"
  CREATE TABLE w(x INTEGER);
  INSERT INTO w VALUES (9223372036854775807),(1);
  CREATE TABLE u(x INTEGER);
  INSERT INTO u VALUES (1);
  CREATE TABLE t(x INTEGER);
  INSERT INTO t VALUES (9223372036854775807),(-1),(1);"

/-- Inspect the validity, ranking, ending and rows of the supplied root choices. -/
private def observe (s : Script) (block : BlockCertificate := {}) := do
  let (st, ps) ← s.statements.head?
  let (.query q subs, _) ← (resolveStatement runContext (db.raw.connection {}).resolveState
    st).toOption | none
  let root ← q.linkReaders? subs
  let c : root.Cert := (((block, CompoundChoices.sample _), root.expansion.children.sample, ()), [])
  let ctx := { EvalContext.plain 0 with parameters := ps }
  let r ← root.run ctx db.raw none c
  return (decide (root.Valid ctx db.raw none c), r.hasRanking, r.ending, r.groups.flatten)

/-- For either order of the compound tie, {name}`ExpressionRoot.run` requires a ranking
from the scalar in its second term. Only the first term determines the ending. -/
example :
    let invalidWindow := (sql "SELECT 7 UNION ALL SELECT (SELECT 1 LIMIT ?) LIMIT 1") .null
    let overflow := sql "SELECT 7 UNION ALL SELECT (SELECT sum(x) FROM w) LIMIT 1"
    let reversed := { ties := [[([Value.null], []), ([7], [])]] : BlockCertificate }
    [invalidWindow, overflow].all (fun s =>
      observe s == some (true, false, .done, [[7]]) &&
      observe s reversed == some (true, false, .done, [[.null]])) = true := by decide +kernel

/-- A scalar softens an unranked compound even when the compound ended successfully.
The enclosing zero limit keeps the fault of the scalar over its source row. -/
example : observe ((sql
    "SELECT (SELECT 7 UNION ALL SELECT (SELECT 1 LIMIT ?) LIMIT 1) LIMIT 0") .null) =
    some (true, false, .may, []) := by decide +kernel

/-- A filter that reads the failed scalar rejects the row and loses its ranking.
A false filter skips that scalar when it occurs only in the projection. -/
example :
    observe ((sql "SELECT 7 WHERE (SELECT 1 LIMIT ?)") .null) = some (true, false, .may, []) ∧
    observe ((sql "SELECT (SELECT 1 LIMIT ?) WHERE 0") .null) = some (true, true, .done, []) := by
  constructor <;> decide +kernel

/-- The compound ends after the first row. The second term's group still requires a
scalar input for its count under {name}`Query.groupMeaning`, even when HAVING discards
the count. The invalid inner window excludes a ranking for {name}`ExpressionRoot.run`. -/
example : observe ((sql r"SELECT 7 UNION ALL
    SELECT count((SELECT 1 LIMIT ?)) FROM u a,u b WHERE json_valid('0') HAVING 0 LIMIT 1") .null) =
    some (true, false, .done, [[7]]) := by decide +kernel

/-- Select the overflow order for the sum of the three rows in the derived source. -/
private def overflowOrder : (tree : Occurrences) → tree.Cert
  | .nil => ()
  | .cons q cs ss =>
    let rows : List (List Value) := [[9223372036854775807], [.integer (-1)], [1]]
    let order : List (List Value) := [[9223372036854775807], [1], [.integer (-1)]]
    let block : BlockCertificate := if q.aggregate then
      {groups := [(rows, {columns := [(0, {rows := some order})]})]} else {}
    ((block, CompoundChoices.sample _), overflowOrder cs, overflowOrder ss)

/-- Give the scalar's source the order that overflows. Its projection has no result row. -/
private def overflowRead (s : Script) := do
  let (stmt, _) ← s.statements.head?
  let (.query q subs, _) ← (resolveStatement runContext (db.raw.connection {}).resolveState
    stmt).toOption | none
  let root ← q.linkReaders? subs
  if h : 0 < root.expansion.bodies.length then
    let i : Fin root.expansion.bodies.length := ⟨0,h⟩
    let b := root.expansion.bodies[i]
    let absent : (r : ExpressionReader) → r.Pick
      | .scalar => none
      | .membership | .existence => ()
    let entry : ExpressionEntry root := ⟨i, none, overflowOrder b.tree, absent b.reader⟩
    let cert := (root.tree.sample, [entry])
    let ctx := EvalContext.plain 0
    let r ← root.run ctx db.raw none cert
    return (decide (root.Valid ctx db.raw none cert), r.hasRanking, r.ending, r.groups.flatten)
  else none

/-- The two valid certificates disprove universal success for the scalar projection.
The stored order ranks the maximum integer. The overflow order supplies no ranking. -/
example :
    let s := sql "SELECT (SELECT s FROM (SELECT sum(x) AS s FROM t))"
    observe s = some (true, true, .done, [[9223372036854775807]]) ∧
    overflowRead s = some (true, false, .may, [[.null]]) := by
  constructor <;> decide +kernel

/-- A softened scalar supplies no rows to the resolved table function or compound sort key. -/
private def failedRead : EvalContext :=
  { EvalContext.plain 0 with subqueries := fun _ _ => {rows := [], fault := .may} }

/-- A resolved table function discards its input after the failed scalar read.
{name}`Query.runBlockOccurrences` still checks the argument on that input row. -/
example :
    let q : Query := {
      sources := [⟨.inner, .each (.subquery 0) none, none⟩], filter := none,
      aggregate := false, groupBy := [], columns := [], names := [], orderBy := [],
      offset := 0, limit := none }
    (q.runBlockOccurrences failedRead db.raw none ⟨[[]], 0, .none, []⟩ {} (fun _ => []) true).map
      (·.hasRanking) = some false := by decide +kernel

/-- A compound sort reads its expression on each combined row. With no combined row,
{name}`Compound.runOccurrences` needs no answer for that expression. -/
example :
    let cmp : Compound := ⟨0, [], []⟩
    let q : Query := {
      sources := [], filter := none, aggregate := false, groupBy := [], columns := [],
      names := ["v"], orderBy := [{key := .expression (.subquery 1)}], offset := 0,
      limit := none, compound := some cmp }
    let ranked := fun groups => (cmp.runOccurrences failedRead q [] [some {groups}] {}
      (CompoundChoices.sample _) true).map (·.hasRanking)
    ranked [[[1]]] = some false ∧ ranked [] = some true := by constructor <;> decide +kernel

end ExpressionRankingCases
