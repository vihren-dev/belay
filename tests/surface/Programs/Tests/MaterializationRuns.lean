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

end MaterializationRuns
