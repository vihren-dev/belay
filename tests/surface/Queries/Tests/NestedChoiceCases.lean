import Belay
import Belay.Sqlite.Model.Finders

set_option sql.check false
set_option doc.verso true

/-! Compare {lit}`LinkedRoot.check` with the default run. An unordered limit can
select different rows. An outer concatenation can observe a different inner tie order. -/

namespace NestedChoiceCases

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Resolved

/-- Replace only the ties of the first child's sample certificate. -/
def firstChildTies (ties : List (List Record)) :
    (tree : Occurrences) → tree.Cert
  | .cons _ (.cons _ cs ss) siblings =>
    (({}, CompoundChoices.sample _),
      (({ ties }, CompoundChoices.sample _), cs.sample, ss.sample), siblings.sample)
  | tree => tree.sample

/-- Check the supplied inner tie order, and read the concrete rows of the sample on the same
resolved statement and database. A broken or uncovered query has no answer. -/
private def choices (db : Database) (script : Script) (ties : List (List Record))
    (wanted : List (List (List Value))) : Option (Bool × List (List Value)) := do
  let (stmt, _) ← script.statements.head?
  let conn := db.raw.connection {}
  let database := conn.state.database
  let (.query q subs, _) ← (resolveStatement runContext conn.resolveState stmt).toOption | none
  let root ← q.link? subs
  let ctx := statementContext 0 {} [] database subs
  let defaultRun ← root.run ctx database none root.tree.sample
  guard (defaultRun.ending == .done)
  return (root.check ctx database none (firstChildTies ties root.tree)
    (wanted.map Bags.Bag.ofList), defaultRun.groups.flatten)

/-- A scan of 3, 2, 1 supplies the inner limit before the outer sort. -/
private def numbers : Database := db! r"
  CREATE TABLE t(x INTEGER);
  INSERT INTO t VALUES (3),(2),(1);"

/-- The certificate puts 1 and 2 inside the inner window. The stable scan puts 3 and 2 there. -/
example : choices numbers (sql "SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x")
    [[([.integer 1], []), ([.integer 2], []), ([.integer 3], [])]]
    [[[.integer 1]], [[.integer 2]]] = some (true, [[.integer 2],[.integer 3]]) := by decide +kernel

/-- Test the single-ranking law on the actual resolved source. A failed link gives no answer. -/
private def listed (db : Database) (script : Script) : Option Bool := do
  let (stmt, _) ← script.statements.head?
  let conn := db.raw.connection {}
  let (.query q subs, _) ← (resolveStatement runContext conn.resolveState stmt).toOption | none
  let root ← q.link? subs
  return (root.onlyRanking (statementContext 0 {} [] db.raw subs) db.raw none).isSome

/-- An outer sort cannot recover the row discarded by the unordered inner limit. -/
example : listed numbers (sql "SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x") =
    some false := by decide +kernel

/-- Cutting a tie leaves one ranking when both rows have the same visible value. -/
example :
    (let repeated := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(1);"
     listed repeated (sql "SELECT x FROM (SELECT x FROM t LIMIT 1)") = some true) := by
  decide +kernel

/-- A unique inner sort key fixes the cut. The parent reads a fixed bag. -/
example : listed numbers (sql "SELECT x FROM (SELECT x FROM t ORDER BY x LIMIT 2)") =
    some true := by decide +kernel

/-- A zero outer window skips the source even when the inner window cuts a tie. -/
example : listed numbers (sql "SELECT x FROM (SELECT x FROM t LIMIT 2) LIMIT 0") =
    some true := by decide +kernel

/-- The union of identical integer representatives fixes a bag. An unordered limit on
that union can select a different pair. Both tests read the compound as a source. -/
example : listed numbers (sql "SELECT * FROM (SELECT x FROM t UNION SELECT x FROM t)") =
    some true ∧
    listed numbers (sql "SELECT * FROM (SELECT x FROM t UNION SELECT x FROM t LIMIT 2)") =
      some false := by decide +kernel

/-- NOCASE equates the two spellings. Choosing the representative changes the visible row. -/
example :
    (let db := db! r"CREATE TABLE t(a TEXT COLLATE NOCASE);
       INSERT INTO t VALUES ('a'),('A');"
     listed db (sql "SELECT * FROM (SELECT a FROM t UNION SELECT a FROM t)") =
       some false) := by decide +kernel

/-- Two rows tie on x. The descending index can visit row four before row two. -/
private def pairs : Database := db! r"
  CREATE TABLE t(id INTEGER, x INTEGER);
  CREATE INDEX by_x ON t(x, id DESC);
  INSERT INTO t VALUES (1,3),(2,1),(3,2),(4,1);"

/-- The inner order admits both arrangements of the first tie. The outer aggregate sees the
chosen arrangement. The default retains the stored order of the tie. -/
example : choices pairs (sql "SELECT group_concat(id) FROM (SELECT id,x FROM t ORDER BY x)")
    [[([.integer 4,.integer 1],[.integer 1]), ([.integer 2,.integer 1],[.integer 1])]]
    [[[.text [52,44,50,44,51,44,49]]]] = some (true, [[.text [50,44,52,44,51,44,49]]]) := by
  decide +kernel

/-- Resolve and link the query before searching. Report the budget outcome and recheck
each returned certificate with the public check. No candidate certificate is supplied. -/
private def search (db : Database) (script : Script) (wanted : List (List (List Value)))
    (budget : Nat) : Option (Certificates.SearchOutcome Bool) := do
  let (stmt, _) ← script.statements.head?
  let (.query q subs, _) ← (resolveStatement runContext (db.raw.connection {}).resolveState
    stmt).toOption | none
  let root ← q.link? subs
  let ctx := statementContext 0 {} [] db.raw subs
  let target := wanted.map Bags.Bag.ofList
  return match root.findCertificate ctx db.raw none target budget with
    | .found c => .found (root.check ctx db.raw none c target)
    | .stoppedAtLimit => .stoppedAtLimit
    | .exhausted => .exhausted

/-- A budget of one finds the sample. The same budget stops before trying the child
arrangement needed for 1, 2. A larger budget finds that arrangement. -/
example :
    (let script := sql "SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x"
     let sample := [[[Value.integer 2]], [[Value.integer 3]]]
     let wanted := [[[Value.integer 1]], [[Value.integer 2]]]
     search numbers script sample 0 = some .stoppedAtLimit ∧
     search numbers script sample 1 = some (.found true) ∧
     search numbers script wanted 1 = some .stoppedAtLimit ∧
     search numbers script wanted 32 = some (.found true)) := by decide +kernel

/-- Even when the visible rows equal the target, an inner tie entry with a missing
row fails the linked check. -/
example : choices numbers (sql "SELECT x FROM (SELECT x FROM t LIMIT 2) ORDER BY x")
    [[([.integer 3], [])]] [[[.integer 2]], [[.integer 3]]] =
      some (false, [[.integer 2], [.integer 3]]) := by decide +kernel

/-- The finder decodes the nondefault concatenation from the target and checks the
complete witness with no supplied child tie order. -/
example : search pairs (sql "SELECT group_concat(id) FROM (SELECT id,x FROM t ORDER BY x)")
    [[[.text [52,44,50,44,51,44,49]]]] 64 = some (.found true) := by decide +kernel


/-- The default UNION keeps the lowercase representative. The next search must select
the uppercase representative from the NOCASE class and pass the compound check. -/
example :
    (let db := db! r"CREATE TABLE t(a TEXT COLLATE NOCASE); INSERT INTO t VALUES ('a'),('A');"
     let script := sql "SELECT a FROM t UNION SELECT a FROM t"
     search db script [[[.text [65]]]] 1 = some .stoppedAtLimit ∧
     search db script [[[.text [65]]]] 64 = some (.found true)) := by decide +kernel

/-- Reverse the input to the concatenation of 1 and 2. Keep the sample at other occurrences. -/
private def reverseConcat : (tree : Occurrences) → tree.Cert
  | .nil => ()
  | .cons q cs ss =>
    let concat := q.columns.any fun | .aggregate (.groupConcat ..) => true | _ => false
    let block : BlockCertificate := if concat then
      { groups := [([[.integer 1], [.integer 2]],
          { columns := [(0, { rows := some [[.integer 2], [.integer 1]] })] })] }
      else {}
    ((block, CompoundChoices.sample _), reverseConcat cs, reverseConcat ss)

/-- Run both concatenation orders on the resolved compound and test both certificates. -/
private def demandEndings (script : Script) := do
  let db := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2);
    CREATE TABLE u(x INTEGER); INSERT INTO u VALUES (9223372036854775807),(1);"
  let (stmt, parameters) ← script.statements.head?
  let (.query q subs, _) ← (resolveStatement runContext
    (db.raw.connection {}).resolveState stmt).toOption | none
  let root ← q.link? subs
  let ctx := statementContext 0 {} parameters db.raw subs
  let sample ← root.run ctx db.raw none root.tree.sample
  let reversed ← root.run ctx db.raw none (reverseConcat root.tree)
  return (sample.valid, sample.ending, reversed.valid, reversed.ending, reversed.groups.flatten,
    root.readiness ctx db.raw none)

/-- The window can skip the overflowing sum after the filtered concatenation. -/
private def demandSum (limit : Value) : Script :=
  (sql r"SELECT 1 FROM (SELECT group_concat(x) AS s FROM t) WHERE s='2,1'
    UNION ALL SELECT sum(x) FROM u LIMIT ?") limit

/-- The sample reaches the overflowing sum. In reverse order the filter passes, so the first
row fills the window. Both certificates are valid and readiness refuses the compound. -/
example : (demandEndings (demandSum (.integer 1)) ==
    some (true, .overflow false, true, .done, [[.integer 1]], some .may)) = true := by
  decide +kernel

/-- With room for two rows the right sum always runs. In reverse order a row comes first,
so the model gives an uncertain ending. Both certificates are valid. -/
example : (demandEndings (demandSum (.integer 2)) ==
    some (true, .overflow false, true, .may, [[.integer 1], [.null]], some .may)) = true := by
  decide +kernel

/-- The linked finder decodes the derived column alone and after another source. The
finder also decodes a second aggregate column when the parent hides the first. -/
example :
    let db := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2),(3),(4),(5),(6);
      CREATE TABLE o(g INTEGER); INSERT INTO o VALUES (1);"
    let s := Value.text "6,5,4,3,2,1".toUTF8.toList
    search db (sql "SELECT s FROM (SELECT group_concat(x) AS s FROM t)")
      [[[s]]] 2 = some (.found true) ∧
    search db (sql "SELECT s FROM (SELECT count(*) AS n,group_concat(x) AS s FROM t)")
      [[[s]]] 2 = some (.found true) ∧
    search db (sql "SELECT o.g,s FROM o,(SELECT group_concat(x) AS s FROM t)")
      [[[.integer 1,s]]] 2 = some (.found true) := by decide +kernel

end NestedChoiceCases
