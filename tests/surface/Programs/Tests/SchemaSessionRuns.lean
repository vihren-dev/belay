import Belay

set_option doc.verso true
set_option sql.orderWarnings false

/-! Connection-local pagers, overlapping transactions and cached statement lifetimes. -/

namespace SchemaSessionRuns

open Belay.Sqlite
open Belay.Sqlite.SqliteProgram

/-- Two handles sharing MAIN and a third with a warm cache. -/
private def opened : SqliteProgram Unit := do
  openConnection 1 (some "orders")
  openConnection 2 (some "orders")
  openConnection 3 (some "orders")
  discard <| onConnection 1 (sql r"CREATE TABLE t(x)")
  discard <| onConnection 3 (sql r"SELECT 1")

/-- A cold handle needs a transient reader during preparation.
The warm handle can write a private table with the peer lock held. -/
private def cold : SqliteProgram (List Reply) := do
  opened
  discard <| onConnection 1 (sql r"BEGIN EXCLUSIVE")
  discard <| onConnection 2 (sql r"CREATE TEMP TABLE log(x)")
  onConnection 3 (sql r"CREATE TEMP TABLE log(x); INSERT INTO log VALUES(1); SELECT * FROM t")

#guard cold.run.outputs.drop 3 == [(2, .error 5), (3, .done 0), (3, .done 1), (3, .error 5)]

/-- A deferred transaction with only TEMP writes sees a peer commit
on MAIN. Its own rollback cannot restore a stale MAIN. -/
private def refresh : SqliteProgram (List Reply) := do
  opened
  discard <| onConnection 2 (sql r"CREATE TEMP TABLE log(x); BEGIN; INSERT INTO log VALUES(1)")
  discard <| onConnection 1 (sql r"INSERT INTO t VALUES(2)")
  onConnection 2 (sql r"SELECT x FROM t; ROLLBACK; SELECT x FROM t; SELECT x FROM log")

#guard refresh.run.value.toOption == some [.rows [[.integer 2]], .done 0, .rows [[.integer 2]], .rows []]

/-- A blocked implicit commit loses the log entry. A blocked explicit
commit keeps it until the same transaction can retry. -/
private def retry : SqliteProgram (List Reply) := do
  opened
  discard <| onConnection 1 (sql r"BEGIN; SELECT * FROM t")
  discard <| onConnection 2 (sql r"CREATE TEMP TABLE log(x);
    CREATE TEMP TRIGGER tr AFTER INSERT ON main.t BEGIN INSERT INTO log VALUES(new.x); END;
    INSERT INTO t VALUES(7); SELECT * FROM log; BEGIN; INSERT INTO t VALUES(8); COMMIT")
  discard <| onConnection 1 (sql r"ROLLBACK")
  onConnection 2 (sql r"COMMIT; SELECT * FROM log; SELECT * FROM t; SELECT total_changes()")

#guard (retry.run.outputs.drop 6).take 5 == [(2, .error 5), (2, .bag []), (2, .done 0), (2, .done 1), (2, .error 5)]
#guard retry.run.value.toOption == some [.done 0, .rows [[.integer 8]], .rows [[.integer 8]], .rows [[.integer 3]]]

/-- Prepare one statement using the public syntax accepted by a script. -/
private def save (s : SqliteSystem) (id : Int) (api : Model.PrepareApi) (script : Script) :
    Except String SqliteSystem := do
  let [(stmt, _)] := script.statements | throw "Supply one statement."
  s.prepareSql 2 id runContext api stmt

/-- Discarded preparation of a TEMP table opens a pager without
creating a table. BEGIN IMMEDIATE subsequently reserves both. -/
private def discarded : Option Bool := do
  let start ← (save opened.run.system 9 .v2 (sql r"CREATE TEMP TABLE x(v)")).toOption
  let ready ← (start.finalizeSql 2 9).toOption
  let next := (onConnection 2 (sql r"BEGIN IMMEDIATE")).run ready
  let h ← next.system.handles.lookup 2
  return h.access == .reserved && h.bindings.temp.access == .reserved &&
    h.session.state.database.temp.catalog.isEmpty && h.statements.isEmpty

#guard discarded == some true

/-- A peer drop followed by a create changes the table shape.
Automatic reprepare must apply the new parameter to the new program. -/
private def cached (api : Model.PrepareApi) : Option Output := do
  let s ← (save opened.run.system 5 api ((sql r"SELECT *, ? FROM t") .null)).toOption
  let next := (onConnection 1 (sql r"DROP TABLE t; CREATE TABLE t(x,y); INSERT INTO t VALUES(3,4)")).run s
  let .continued out _ _ := next.system.stepSql 2 5 runContext none 0 [.integer 5] | none
  return out

#guard cached .v1 == some (.error 1)
#guard cached .v2 == some (.bag [[.integer 3, .integer 4, .integer 5]])
#guard cached .v3 == cached .v2

/-- A private shadow can steal an unqualified reference on reprepare. -/
private def shadow : Option Output := do
  let s ← (save opened.run.system 5 .v2 (sql r"SELECT x FROM t")).toOption
  let next := (onConnection 2 (sql r"CREATE TEMP TABLE t(x); INSERT INTO temp.t VALUES(7)")).run s
  let .continued out _ _ := next.system.stepSql 2 5 runContext none 0 [] | none
  return out

#guard shadow == some (.bag [[.integer 7]])

/-- Two handles see the same MAIN image. Handle 2 shadows its table with
a private table and has a different change count. -/
private def shared : SqliteSystem := (do
  openConnection 1 (some "orders")
  openConnection 2 (some "orders")
  discard <| onConnection 1 (sql r"CREATE TABLE t(x); INSERT INTO t VALUES (1)")
  discard <| onConnection 2 (sql r"CREATE TEMP TABLE t(x); INSERT INTO t VALUES (7),(8)")
  : SqliteProgram Unit).run.system

/-- Either private row can be first. Both share the same successor. -/
private def readOne : SqliteProgram (List Reply) :=
  onConnection 2 (sql r"SELECT x FROM t LIMIT 1")

#guard (readOne.run shared).replies == [(2, .rows [[.integer 7]])]
#guard (readOne.runAll shared).length == 1
example : readOne.Branch shared none 0 (readOne.run shared) :=
  SqliteProgram.Branch.actual readOne shared none 0
#guard (readOne.run shared).outputs == [(2, .oneOf [orderedResult [[7]], orderedResult [[8]]])]
#guard ((onConnection 1 (sql r"SELECT x, changes() FROM t")).run shared).replies ==
    [(1, .rows [[.integer 1, .integer 1]])]
#guard ((onConnection 2 (sql r"SELECT x, changes() FROM t ORDER BY x")).run shared).replies ==
    [(2, .rows [[.integer 7, .integer 2], [.integer 8, .integer 2]])]

/-- A script returns replies through the host program and raw descriptors
through the script interface. Both use the same private table. -/
private def privateRead : Bool := Id.run do
  let some h := shared.handles.lookup 2 | return false
  let script := sql r"SELECT x FROM t LIMIT 1"
  let result := (send script).runSession h.session
  return result.outputs == (script.runSession h.session).outputs &&
    result.value == some result.replies && result.replies == [.rows [[.integer 7]]]

#guard privateRead

/-- A scan needs random rowid allocation, while the order starting with
NULL succeeds. A second handle reads only the published MAIN image. -/
private def mixedSetup (privateSource : Bool) : SqliteProgram Unit := do
  openConnection 1 (some "copy")
  openConnection 2 (some "copy")
  discard <| onConnection 1 (sql r"CREATE TABLE t(id INTEGER PRIMARY KEY);
    CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER); INSERT INTO s(x) VALUES(17)")
  if privateSource then
    discard <| onConnection 1 (sql r"CREATE TEMP TABLE s(id INTEGER PRIMARY KEY, x INTEGER)")
  else
    discard <| onConnection 1 (sql r"DELETE FROM s")
  discard <| onConnection 1 (sql r"CREATE INDEX sx ON s(x); INSERT INTO s(x) VALUES(9223372036854775807),(NULL)")

/-- Read the published file on the second connection. -/
private def mixedCopy (privateSource : Bool) : SqliteProgram (List Reply) := do
  mixedSetup privateSource
  discard <| onConnection 1 (sql r"INSERT INTO t(id) SELECT x FROM s")
  onConnection 2 (sql r"SELECT id FROM t ORDER BY id")

/-- Check that {name}`SqliteProgram.runAll` keeps the gap alongside the concrete cross-handle witness. -/
private def retainsWitness (privateSource : Bool) : Bool := Id.run do
  let [gap, success] := (mixedCopy privateSource).runAll | return false
  let .error _ := gap.value | return false
  let .ok replies := success.value | return false
  return replies == [.rows [[1], [9223372036854775807]]]

#guard retainsWitness false
#guard retainsWitness true

/-- A saved statement exposes the same partial coverage as direct SQL. -/
private def savedCopy : Bool := Id.run do
  let some s := (save (mixedSetup false).run.system 7 .v2
    (sql r"INSERT INTO t(id) SELECT x FROM s")).toOption | return false
  let (.ended _, [witness]) := s.preparedCoverage 2 7 runContext none 0 [] | return false
  return witness.output == .done 2 &&
    ((onConnection 1 (sql r"SELECT id FROM t ORDER BY id")).run witness.next).replies ==
      [(1, .rows [[1], [9223372036854775807]])]

#guard savedCopy

end SchemaSessionRuns
