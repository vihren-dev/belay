import Belay

set_option doc.verso true
set_option sql.orderWarnings false

/-! Check SqliteProgram.runAll and SqliteSystem.prepareSql across TEMP and MAIN. -/

namespace MaterializationRuns

open Belay.Sqlite
open Belay.Sqlite.SqliteProgram

/-- Two handles share one file. The last inserted rowid differs from
the number of source rows so a counter overwrite is observable. -/
private def opened : SqliteProgram Unit := do
  openConnection 1 (some "copy")
  openConnection 2 (some "copy")
  discard <| onConnection 1 (sql r"CREATE TABLE s(id INTEGER PRIMARY KEY,x INT);
    INSERT INTO s VALUES(1,3),(2,2),(17,1)")

/-- One successful reply admits six assignments. Each private backup
supplies the same values to the restored file in its own rowid order.
The other handle cannot read TEMP. DROP cannot undo the restore. -/
private def restore : SqliteProgram (List Reply) := do
  discard <| onConnection 1 (sql r"CREATE TEMP TABLE b AS SELECT x FROM main.s;
    SELECT changes(),total_changes(),last_insert_rowid()")
  discard <| onConnection 2 (sql r"SELECT x FROM b")
  discard <| onConnection 1 (sql r"DELETE FROM s; INSERT INTO s(x) SELECT * FROM temp.b;
    DROP TABLE b; SELECT changes(),total_changes(),last_insert_rowid()")
  onConnection 2 (sql r"SELECT x FROM s ORDER BY id")

/-- Compare every branch with the observed counters and peer visibility.
A rejection of a peer read must not stop later statements. -/
private def checkRestore : Bool := Id.run do
  let runs := restore.runAll opened.run.system
  let answers := runs.map fun run => run.value.toOption
  let expected := (Model.Bags.permutationsOf ([1, 2, 3] : List Value)).map fun order =>
    some [Reply.rows (order.map fun v => [v])]
  return answers.isPerm expected && runs.all fun run =>
    run.replies.take 7 == [(1, .done 0), (1, .rows [[3, 3, 17]]), (2, .error 1),
      (1, .done 3), (1, .done 3), (1, .done 0), (1, .rows [[3, 9, 3]])]

#guard checkRestore

/-- The rollback discards the copied table and leaves the source available. -/
private def rollback : SqliteProgram (List Reply) := do
  onConnection 1 (sql r"BEGIN; CREATE TEMP TABLE tmp AS SELECT x FROM s ORDER BY x;
    ROLLBACK; SELECT * FROM tmp; SELECT x FROM s ORDER BY id")

#guard (rollback.run opened.run.system).value.toOption ==
  some [.done 0, .done 0, .done 0, .error 1, .rows [[3], [2], [1]]]

/-- Saving a CTAS opens TEMP without publishing the table. A schema
change on the other handle invalidates the plan. A modern prepare
resolves the source again and uses the binding supplied at step time. -/
private def prepared (api : Model.PrepareApi) : Option Output := do
  let [(stmt, _)] := ((sql r"CREATE TEMP TABLE t AS SELECT *, ? AS v FROM s ORDER BY id") .null).statements
    | none
  let s ← (opened.run.system.prepareSql 2 7 runContext api stmt).toOption
  let h ← s.handles.lookup 2
  guard (h.bindings.temp.opened && h.session.state.database.temp.catalog.isEmpty && h.bindings.temp.access == .unlocked)
  let changed := (onConnection 1 (sql r"ALTER TABLE s ADD COLUMN y DEFAULT 9")).run s
  let .continued out next _ := changed.system.stepSql 2 7 runContext none 0 [.integer 5] | none
  if out.isError then return out
  let read := (onConnection 2 (sql r"SELECT y, v FROM t ORDER BY id LIMIT 1")).run next
  return (← read.outputs.head?).2

#guard prepared .v1 == some (.error 1)
#guard prepared .v2 == some (.bag [[9, 5]])
#guard prepared .v3 == prepared .v2

/-- SqliteHandle.compile opens TEMP before a missing source fails
preparation. It publishes no table and holds no lock. -/
private def failedPrepare : Bool := Id.run do
  let some h := opened.run.system.handles.lookup 2 | return false
  let [(stmt, _)] := (sql r"CREATE TEMP TABLE t AS SELECT * FROM absent").statements
    | return false
  let .ok (.failed next 1) := h.compile [] runContext .v2 stmt | return false
  return !h.bindings.temp.opened && next.bindings.temp.opened &&
    next.bindings.temp.access == .unlocked && next.session.state.database.temp.catalog.isEmpty

#guard failedPrepare

/-- Eight free occurrences exceed the concrete listing budget. A stop
cannot erase the sampled successor or certify that its order is unique. -/
private def large : SqliteProgram (List Reply) := do
  discard <| onConnection 1 (sql r"INSERT INTO s(x) VALUES(4),(5),(6),(7),(8)")
  discard <| onConnection 1 (sql r"CREATE TEMP TABLE b AS SELECT x FROM s")
  onConnection 1 (sql r"SELECT count(*) FROM b")

/-- The gap and the concrete read travel on separate paths. -/
private def keepsSample : Bool := Id.run do
  let [gap, sample] := large.runAll opened.run.system | return false
  let .error _ := gap.value | return false
  return sample.value.toOption == some [.rows [[8]]]

#guard keepsSample

/-- ADR 37 D11. Every copied layout has a fixed first row. Both layouts
are possible, but no execution changes its answer between the two reads. -/
private def pointReads : SqliteProgram (List Reply) := do
  discard <| onConnection 1 (sql r"CREATE TABLE people(name TEXT);
    INSERT INTO people VALUES ('Alice'),('Bob')")
  onConnection 1 (sql r"CREATE TEMP TABLE copied AS SELECT * FROM people;
    SELECT count(*) FROM copied;
    SELECT name FROM copied WHERE rowid=1;
    SELECT name FROM copied WHERE rowid=1")

/-- Check that {lean}`pointReads.runAll` returns both complete traces and preserves the first rowid answer. -/
private def sameSlot : Bool := Id.run do
  let answers := (pointReads.runAll opened.run.system).map fun run => run.value.toOption
  let expected := ["Alice", "Bob"].map fun name =>
    let read := Reply.rows [[.text name.toUTF8.toList]]
    some [Reply.done 0, .rows [[2]], read, read]
  return answers.isPerm expected

#guard sameSlot

/-- Check {name}`Model.RowAssignment.replaceWitness` on committed, live and
saved copies of a table. A rollback must keep an observation of saved data.
A second attempt with a stale witness must fail. -/
private def sharedPin : Bool := Id.run do
  let setup := onConnection 1 (sql r"CREATE TABLE d AS SELECT x FROM s ORDER BY x; BEGIN")
  let s := (setup.run opened.run.system).system
  let original : Model.RowAssignment := Model.Bags.Assignment.fresh 1 [[1], [2], [3]]
  let some pinned := original.pin 1 [3] | return false
  let places : List Model.RowLocation :=
    [.file "copy", .live 1 .main, .saved 1 .main, .live 2 .main].map
      fun (image : Model.RowImage) => ⟨image, name! "d"⟩
  let some t := original.replaceWitness pinned places s | return false
  if (original.replaceWitness pinned places t).isSome then return false
  let read := onConnection 1 (sql r"ROLLBACK; SELECT x FROM d WHERE rowid=1")
  let peer := onConnection 2 (sql r"SELECT x FROM d WHERE rowid=1")
  let after := read.run t
  return after.value.toOption == some [.done 0, .rows [[3]]] &&
    (peer.run after.system).value.toOption == some [.rows [[3]]]

#guard sharedPin

/-- Exercise {name}`Model.SqliteSystem.delayCopy` on an eight-row copy
that exceeds the concrete order budget. Restrict its first row and read the
selected value through a second handle. Sliced queries must fall back. -/
private def delayed (prepared : Bool) : Bool := Id.run do
  let setup := onConnection 1 (sql r"INSERT INTO s(x) VALUES(4),(5),(6),(7),(8)")
  let initial := (setup.run opened.run.system).system
  let [(stmt, _)] := (sql r"CREATE TABLE d AS SELECT x FROM s").statements | return false
  let [(limited, _)] := (sql r"CREATE TABLE d AS SELECT x FROM s LIMIT 2").statements | return false
  let some (h, restricted) := initial.activeProgram 1 none runContext limited | return false
  if (initial.delayCopy 1 h restricted runContext.profile none 0 []).isSome then return false
  let key := if prepared then some (7 : Int) else none
  let some base := if prepared then (initial.prepareSql 1 7 runContext .v2 stmt).toOption
    else some initial | return false
  let some (ready, plan) := base.activeProgram 1 key runContext stmt | return false
  let some (execution, group) := base.delayCopy 1 ready plan runContext.profile none 0 [] | return false
  if group.assignment.pool.length != 8 || group.locations.length != 3 then return false
  let query := sql r"SELECT x FROM d WHERE rowid=1"
  let [(read, _)] := query.statements | return false
  let some (peer, request) := execution.next.activeProgram 2 none runContext read | return false
  let some (some slot) := group.readKey 2 peer (request.livePlan peer) [] | return false
  if (group.probes execution.next slot 7).isSome then return false
  let some probes := group.probes execution.next slot 8 | return false
  let mut replies := []
  for (next, constrained) in probes do
    let some [(_, _)] := constrained.probes next slot 1 | return false
    let some [answer] := ((onConnection 2 query).run next).value.toOption | return false
    replies := answer :: replies
  let expected := (List.range 8).map fun i => Reply.rows [[.integer (Int.ofNat i + 1)]]
  return replies.isPerm expected

#guard delayed false
#guard delayed true

/-- Check {name}`Model.RowGroup.restoreTarget` and {name}`Model.RowGroup.dropTemp`.
The original TEMP assignment must remain visible through the restored MAIN
table and its peer after dropping the only source name. -/
private def restorePin : Bool := Id.run do
  let setup := onConnection 1 (sql r"CREATE TABLE d(x INT)")
  let s := (setup.run opened.run.system).system
  let [(copy, _), (insert, _), (drop, _)] := (sql r"CREATE TEMP TABLE b AS SELECT x FROM s;
    INSERT INTO d SELECT * FROM b; DROP TABLE b").statements | return false
  let some (h, p) := s.activeProgram 1 none runContext copy | return false
  let some (e, g) := s.delayCopy 1 h p runContext.profile none 0 [] | return false
  let some (owner, write) := e.next.activeProgram 1 none runContext insert | return false
  let plan := write.livePlan owner
  let some name := g.restoreTarget 1 owner plan | return false
  let .continued out next [] := e.next.runSession 1 runContext none 1 insert [] | return false
  let some both := g.restored e.next 1 owner plan.slot name ⟨out, next⟩ | return false
  let some (caller, ddl) := next.activeProgram 1 none runContext drop | return false
  let some remaining := both.dropTemp 1 caller (ddl.livePlan caller) | return false
  let .continued (.done _) after [] := next.runSession 1 runContext none 2 drop [] | return false
  let some choices := remaining.probes after 1 3 | return false
  let read := onConnection 2 (sql r"SELECT x FROM d WHERE rowid=1")
  let replies := choices.map fun (sys, _) => (read.run sys).value.toOption
  return replies.isPerm ([1, 2, 3].map fun x => some [Reply.rows [[.integer x]]])

#guard restorePin

/-- Check {name}`Model.RowCandidate.search` on a rebuild with unrelated
DDL and a restored table. A second handle can observe any original row,
but the first answer must remain stable when read again. -/
private def history : Bool := Id.run do
  let setup := onConnection 1 (sql r"CREATE TABLE d(id TEXT PRIMARY KEY NOT NULL, x TEXT);
    INSERT INTO d VALUES ('b','q'),('a','s'),('c','q'),('d','s'),('e','q'),('f','s'),('g','q'),('h','s');
    CREATE TABLE old(y INTEGER)")
  let mut c : Model.RowCandidate := { system := (setup.run opened.run.system).system }
  let requests := (sql r"CREATE TEMP TABLE b AS SELECT * FROM d;
    SELECT id, x FROM temp.b ORDER BY id;
    CREATE TABLE newer(y INTEGER);
    INSERT INTO newer SELECT * FROM old;
    DROP TABLE old;
    ALTER TABLE newer RENAME TO old;
    DELETE FROM d;
    INSERT INTO d SELECT * FROM b;
    DROP TABLE b;
    PRAGMA foreign_keys=ON;
    CREATE INDEX by_y ON old(y);
    ALTER TABLE old ADD COLUMN z INTEGER;
    UPDATE old SET z = (SELECT max(x) FROM s) WHERE y = 1;
    DROP INDEX by_y;
    SELECT id, x FROM d ORDER BY id").statements
  for (stmt, _) in requests do
    let result := c.search 1 none runContext none 0 stmt [] 8
    if result.gap.isSome then return false
    let [(_, next)] := result.replies | return false
    if next.components.isEmpty then return false
    c := next
  let [(read, _)] := (sql r"SELECT id FROM d WHERE rowid=1").statements | return false
  let first := c.search 2 none runContext none 0 read [] 8
  if first.gap.isSome || first.replies.length != 8 then return false
  for (output, next) in first.replies do
    let second := next.search 1 none runContext none 0 read [] 1
    let [(again, _)] := second.replies | return false
    if second.gap.isSome || output != again then return false
  return true

#guard history

/-- Check {name}`Model.RowGroup.transaction` across TEMP rollback and
MAIN publication. Every possible first answer remains fixed after
dropping the backup, undoing the DROP and committing the restore. -/
private def boundaries : Bool := Id.run do
  let initial : Model.RowCandidate := { system := opened.run.system }
  let [(copy, _), (beginStmt, _), (read, _)] := (sql r"CREATE TEMP TABLE b AS SELECT x FROM s;
    BEGIN; SELECT x FROM b WHERE rowid=1").statements | return false
  let [(_, copied)] := (initial.search 1 none runContext none 0 copy [] 1).replies | return false
  let openedTx := copied.search 1 none runContext none 1 beginStmt [] 1
  let [(_, active)] := openedTx.replies | return false
  if openedTx.work.evaluations != 1 || openedTx.work.resolutions != 0 then return false
  let exhausted := active.search 1 none runContext none 2 beginStmt [] 0
  if exhausted.gap.isNone || exhausted.work.evaluations != 1 || exhausted.replies.length != 1 then return false
  let refused := active.search 1 none runContext none 2 beginStmt [] 1
  if refused.work.evaluations != 2 || refused.work.resolutions != 1 then return false
  let [(create, _)] := (sql r"CREATE TABLE independent(x)").statements | return false
  let unrelated := active.search 1 none runContext none 2 create [] 1
  if unrelated.work.evaluations != 1 || unrelated.work.resolutions != 0 then return false
  let [.permutation g] := active.components | return false
  let stale := { g with assignment := { g.assignment with pool := g.assignment.pool.reverse } }
  let failed := { active with components := [.permutation stale] }.search 1 none runContext none 2 read [] 3
  if failed.work.probes != 3 || failed.work.resolutions != 1 || failed.gap.isNone then return false
  let possibilities := active.search 1 none runContext none 2 read [] 3
  if possibilities.gap.isSome || possibilities.replies.length != 3 then return false
  for (expected, observed) in possibilities.replies do
    let mut c := observed
    for (stmt, _) in (sql r"DROP TABLE b; ROLLBACK; BEGIN; CREATE TABLE d(x INT);
      INSERT INTO d SELECT * FROM b; COMMIT; DROP TABLE b").statements do
      let action := c.search 1 none runContext none 0 stmt [] 1
      if action.gap.isSome then return false
      let [(.done _, next)] := action.replies | return false
      c := next
    let [(peer, _)] := (sql r"SELECT x FROM d WHERE rowid=1").statements | return false
    let answer := c.search 2 none runContext none 0 peer [] 1
    let [(out, _)] := answer.replies | return false
    if answer.gap.isSome || out != expected then return false
  return true

#guard boundaries

/-- Force {name}`Model.RowCandidate.search` to reject a stale second
layout after probing an INSERT source. Preserve concrete samples and
account for each call without an additional fallback. -/
private def stalePoint : Bool := Id.run do
  let mut c : Model.RowCandidate := { system := opened.run.system }
  for (statement, _) in (sql r"CREATE TABLE d(x INT);
      CREATE TEMP TABLE a AS SELECT x FROM s;
      CREATE TEMP TABLE b AS SELECT x FROM s").statements do
    let [(_, next)] := (c.search 1 none runContext none 0 statement [] 1).replies | return false
    c := next
  let [.permutation b, a] := c.components | return false
  let stale := { b with assignment := { b.assignment with pool := b.assignment.pool.reverse } }
  let broken := { c with components := [.permutation stale, a] }
  let [(stmt, _)] := (sql r"INSERT INTO d SELECT x FROM a WHERE rowid=1").statements | return false
  let r := broken.search 1 none runContext none 1 stmt [] 0 3
  return r.gap.isSome && r.work.probes == 3 && r.work.evaluations == 3 &&
    r.work.resolutions == 0 && r.replies.length == 3 &&
    r.replies.all (fun (out, next) => out == .done 1 && next.components.isEmpty)

#guard stalePoint

/-- Reading the whole table in rowid order needs {name}`Model.RowCandidate.fallback`.
A budget of six covers every permutation. Five leaves one concrete answer
and a gap, so its exhaustion cannot prove that answer unique. -/
private def fallback : Bool := Id.run do
  let c : Model.RowCandidate := { system := opened.run.system }
  let [(copy, _), (read, _)] := (sql r"CREATE TEMP TABLE b AS SELECT x FROM s;
    SELECT x FROM b ORDER BY rowid").statements | return false
  let [(_, copied)] := (c.search 1 none runContext none 0 copy [] 1).replies | return false
  let complete := copied.search 1 none runContext none 1 read [] 6
  let partialResult := copied.search 1 none runContext none 1 read [] 5
  let [(out, sample)] := partialResult.replies | return false
  let outputs := complete.replies.map Prod.fst
  return complete.gap.isNone && outputs.eraseDups.length == 6 &&
    complete.work.resolutions == 1 && complete.work.evaluations == 6 &&
    partialResult.work.resolutions == 1 && partialResult.work.evaluations == 1 &&
    partialResult.gap.isSome && outputs.contains out && sample.components.isEmpty

#guard fallback

/-- A peer adds a column between prepare and execution.
{lean}`Model.SqliteSystem.activeProgram` and {lean}`Model.RowCandidate.search` must
refresh the saved star projection and retain every possible first row
even when the listing budget permits only one concrete order. -/
private def refreshedCopy : Bool := Id.run do
  let [(copy, _), (read, _)] := (sql r"CREATE TABLE d AS SELECT * FROM s;
    SELECT x,y FROM d WHERE rowid=1").statements | return false
  let .ok saved := opened.run.system.prepareSql 1 7 runContext .v2 copy | return false
  let changed := (onConnection 2 (sql r"ALTER TABLE s ADD COLUMN y DEFAULT 9")).run saved
  let initial : Model.RowCandidate := { system := changed.system }
  let result := initial.search 1 (some 7) runContext none 0 copy [] 1
  let [(.done _, next)] := result.replies | return false
  if result.gap.isSome || next.components.isEmpty then return false
  let observed := next.search 2 none runContext none 1 read [] 3
  let expected := [1,2,3].map fun x => Output.bag [[.integer x, .integer 9]]
  return observed.gap.isNone && (observed.replies.map Prod.fst).isPerm expected

#guard refreshedCopy

/-- {lean}`@Model.RowGroup.collectReplies` and {lean}`Model.RowGroup.probes`
spend one unit for all three identical payloads.
The two remaining occurrences still occupy two slots. A budget of zero
cannot justify even this one answer. -/
private def repeatedPayload : Bool := Id.run do
  let c : Model.RowCandidate := { system := opened.run.system }
  let [(copy, _), (read, _)] := (sql r"CREATE TABLE d AS SELECT 7 AS x FROM s;
    SELECT x FROM d WHERE rowid=2").statements | return false
  let [(_, copied)] := (c.search 1 none runContext none 0 copy [] 1).replies | return false
  let [.permutation g] := copied.components | return false
  if (g.probes copied.system 2 0).isSome then return false
  let found := copied.search 2 none runContext none 1 read [] 1
  let [(out, next)] := found.replies | return false
  let [.permutation pinned] := next.components | return false
  return found.gap.isNone && found.work.probes == 1 && found.work.evaluations == 1 && out == Output.bag [[7]] &&
    pinned.assignment.pool == [[.integer 7], [.integer 7]] && pinned.assignment.slots == [1, 3]

#guard repeatedPayload

/-- Check {name}`Model.RowCandidate.search` after two reads determine the
last row. The next copy still has all six orders with a budget of one. -/
private def consecutiveCopy : Bool := Id.run do
  let mut c : Model.RowCandidate := { system := opened.run.system }
  for (stmt, _) in (sql r"CREATE TEMP TABLE a AS SELECT x FROM s;
    SELECT x FROM a WHERE rowid=1;
    SELECT x FROM a WHERE rowid=2").statements do
    let result := c.search 1 none runContext none 0 stmt [] 3
    let some (_, next) := result.replies.head? | return false
    if result.gap.isSome then return false
    c := next
  let [(copy, _), (read, _)] := (sql r"CREATE TEMP TABLE b AS SELECT x FROM s;
    SELECT x FROM b ORDER BY rowid").statements | return false
  let copied := c.search 1 none runContext none 3 copy [] 1
  let [(.done _, next)] := copied.replies | return false
  let observed := next.search 1 none runContext none 4 read [] 6
  return copied.gap.isNone && copied.work.evaluations == 0 && observed.gap.isNone &&
    (observed.replies.map Prod.fst).eraseDups.length == 6

#guard consecutiveCopy

end MaterializationRuns
