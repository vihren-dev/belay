import Belay

set_option doc.verso true
set_option sql.orderWarnings false

/-! Exercise the public multi-connection program API. Each check starts from an empty
system and uses only SQL text and the operations available to consumers. -/

namespace SqliteProgramRuns
open Belay.Sqlite
open Belay.Sqlite.SqliteProgram

/-- An existing single-connection program can branch on the output of a statement.
The duplicate key fails. The next statement still runs on that connection. -/
private def recover : Sql (List Output) := do
  let result ← send (sql r"INSERT INTO t VALUES (1)")
  if result == [.error 19] then send (sql r"SELECT id FROM t") else pure []

/-- Handle 2 owns an independent memory database. After handle 1 closes, handle 3
can read its committed row. The insert inside the unfinished transaction is lost. -/
private def reopen : SqliteProgram (List Output) := do
  openConnection 1 (some "orders")
  openConnection 2
  discard <| onConnection 1 (sql r"CREATE TABLE t(id INTEGER PRIMARY KEY); INSERT INTO t VALUES(1)")
  discard <| onConnection 2 (sql r"SELECT id FROM t")
  discard <| onConnection 1 (sql r"BEGIN; INSERT INTO t VALUES(2)")
  close 1
  openConnection 3 (some "orders")
  onConnection 3 recover

#guard reopen.run.value.toOption == some [.bag [[.integer 1]]]
#guard reopen.run.outputs == [(1, .done 0), (1, .done 1), (2, .error 1), (1, .done 0),
  (1, .done 1), (3, .error 19), (3, .bag [[.integer 1]])]
#guard reopen.run.nextIndex == 7
#guard (reopen.run.system.connection 1).isNone

/-- A handle error stops the program before its next SQL call. -/
private def duplicate : SqliteProgram (List Output) := do
  openConnection 1
  openConnection 1
  onConnection 1 (sql r"SELECT 1")

#guard duplicate.run.value.toOption.isNone && duplicate.run.outputs.isEmpty

/-- A scan or an index can supply the first copied value. Each successor must keep
its own rowids through close and reopen, even though both inserts report two changes. -/
private def copy : SqliteProgram (List Output) := do
  openConnection 4 (some "copy")
  discard <| onConnection 4 (sql r"
    CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER);
    CREATE INDEX sx ON s(x);
    CREATE TABLE t(id INTEGER PRIMARY KEY, name INTEGER);
    INSERT INTO s VALUES(1,20),(2,10);
    INSERT INTO t(name) SELECT x FROM s WHERE x > 0;")
  close 4
  openConnection 5 (some "copy")
  onConnection 5 (sql r"SELECT name FROM t WHERE id = 1")

#guard copy.run.value.toOption == some [.bag [[.integer 20]]]
#guard (copy.runAll.map (·.value.toOption)) ==
  [some [.bag [[.integer 20]]], some [.bag [[.integer 10]]]]

end SqliteProgramRuns
