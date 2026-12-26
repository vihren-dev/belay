import Belay

/-! A fixture of `tests/surface_programs_test.py`: the runs of programs (`Belay/Sqlite/Program/Monad.lean`,
`Belay/Sqlite/Claims/Queries.lean`, `Belay/Sqlite/Program/RunLaws.lean`) and of a clock
(`Belay/Sqlite/Program/Script.lean`). The fixture also checks Program.Reply,
Program.Interaction, Claims.ReplyChecks and Claims.InteractionLaws. The kernel checks each example:
- Concrete reply permission, universal checks over ties, and transaction state after a failed BEGIN.
- `query` and `single` on each output kind: rows, one row of one column, several rows, no row,
  `done`, `error` and `oneOf`.
- A statement that reads the clock ends a program without a clock: the rest does not run, and
  the value is none. A program's value can depend on an earlier output.
- The run of `send s` is the model's run of `s`, and `p.run db = db.run p`.
- `CURRENT_TIMESTAMP`, `date('now')` and a DEFAULT of `CURRENT_TIMESTAMP` under `clockAt` give
  SQLite's text, and `Output.unmodeled` under `Env.default`.
- A statement that calls `changes()`, `total_changes()` or `last_insert_rowid()` reads the counter
  of the connection: a write of the run sets it, `Env.newConnection` gives 0, and `Env.default`
  ends the run at a read of a counter that no write set.
- The laws of runs apply to programs and scripts. -/

open Belay.Sqlite

/-- Table `t` with the rows 1 and 2, table `n` without rows, and table `stamps` whose column `at`
has the DEFAULT `CURRENT_TIMESTAMP`. -/
def two : Database := db! r"
  CREATE TABLE t (a INTEGER NOT NULL);
  INSERT INTO t VALUES (1), (2);
  CREATE TABLE n (a);
  CREATE TABLE stamps (id INTEGER PRIMARY KEY, at TEXT DEFAULT CURRENT_TIMESTAMP);"

/-- The value of {lit}`query` and of {lit}`single` on {lit}`two` for the script. -/
def readBoth (script : Script) (one : script.statements.length = 1 := by decide) :
    Option (Except Nat (List (List Value)) × Option Value) :=
  (two.run do return (← query script one, ← single script one)).value

-- Rows, one row of one column, several rows, several columns and no row.
example : readBoth (sql r"SELECT a FROM t ORDER BY a") = some (.ok [[1], [2]], none) := by decide +kernel
example : readBoth (sql r"SELECT max(a) FROM t") = some (.ok [[2]], some 2) := by decide +kernel
example : readBoth (sql r"SELECT 1, 2") = some (.ok [[1, 2]], none) := by decide +kernel
example : readBoth (sql r"SELECT a FROM n") = some (.ok [], none) := by decide +kernel
-- `done`: a statement without rows. An INSERT with RETURNING gives its rows.
example : readBoth (sql r"DELETE FROM n") = some (.ok [], none) := by decide +kernel
example : readBoth (sql r"INSERT INTO n VALUES (7) RETURNING a") = some (.ok [[7]], some 7) := by decide +kernel
-- `error`: the error code; `single` gives none.
example : readBoth (sql r"SELECT a FROM missing") = some (.error 1, none) := by decide +kernel
-- `scalar` preserves an error and distinguishes it from a successful empty read.
example : (two.run (scalar (sql r"SELECT a FROM missing"))).value = some (.error 1) := by decide +kernel
example : (two.run (scalar (sql r"SELECT a FROM n"))).value = some (.ok none) := by decide +kernel
-- `queryBag` forgets the row order and keeps duplicates.
example : (two.run (queryBag (sql r"SELECT 1 FROM t"))).value =
    some (.ok (Model.Bags.Bag.ofList [[1], [1]])) := by decide +kernel
-- `oneOf`: the sample of the first result in the order of `Output.listedResults`.
example : (two.run (sql r"SELECT a FROM t LIMIT 1")).outputs =
    [.oneOf [orderedResult [[1]], orderedResult [[2]]]] := by decide +kernel
example : readBoth (sql r"SELECT a FROM t LIMIT 1") = some (.ok [[1]], some 1) := by decide +kernel

/-- Read `date('now')`, then insert a row. Without a clock, the first statement ends the
program: the INSERT after it does not run, and the value is none. -/
def readsClockFirst : Sql Bool := do
  let stamp ← single (sql r"SELECT date('now')")
  let replies ← send (sql r"INSERT INTO n VALUES (1)")
  pure (stamp.isSome && replies.allOk)

example : (two.run readsClockFirst).outputs = [.unmodeled clockUnmodeled] ∧
    (two.run readsClockFirst).value = none ∧ (two.run readsClockFirst).db.rows "n" = some [] := by decide +kernel

/-- Send an INSERT only when `t` has two rows: the program depends on an earlier output. -/
def insertWhenTwo : Sql (List Reply) := do
  match ← single (sql r"SELECT count(*) FROM t") with
  | some 2 => send (sql r"INSERT INTO t VALUES (3)")
  | _ => pure []

example : (two.run insertWhenTwo).value = some [.done 1] ∧ (two.run insertWhenTwo).db.rows "t" = some [[1], [2], [3]] ∧
    ((two.run insertWhenTwo).db.run insertWhenTwo).value = some [] := by decide +kernel

/-- Two INSERTs, of which the second fails, then `BEGIN` and a query. The run of `send s` is the
model's run of `s`: the same outputs, database and connection. -/
def failsSecond : Script := sql r"INSERT INTO t VALUES (3); INSERT INTO t VALUES (NULL); BEGIN; SELECT a FROM t ORDER BY a"

example : (two.run (send failsSecond)).outputs = (two.raw.run failsSecond).outputs ∧
    (two.run (send failsSecond)).outputs = [.done 1, .error 19, .done 0, Output.ordered [[1], [2], [3]]] ∧
    (two.run (send failsSecond)).db.raw = (two.raw.run failsSecond).connection.state.database ∧
    (two.run (send failsSecond)).transaction = (two.raw.run failsSecond).connection.state.snapshot ∧
    (two.run (send failsSecond)).value = some ((two.raw.run failsSecond).outputs.filterMap Reply.sample?) := by
  decide +kernel
example : (two.run failsSecond).value =
    some [.done 1, .error 19, .done 0, .rows [[1], [2], [3]]] ∧
    (two.run failsSecond).value.map (fun replies => replies.allOk) = some false := by decide +kernel
example (s : Script) : two.run s = Run.ofValid two (SqlRun.ofScript (two.raw.run s))
    (Script.run_database_valid s two Env.default)
    ((send s).firstPermits none 0 two.raw.connection) :=
  Database.run_script_default two s
example (p : Sql Bool) : p.run two = two.run p := rfl
example (s : Script) (env : Env) : two.run s env = (send s).run two env := rfl

-- The clock: each statement that reads it gets SQLite's text of the time of `clockAt`.
example : clockAt "2026-10-20 12:00:00" = Env.atTime 212659257600000 := rfl
example : (two.run (env := clockAt "2026-10-20 12:00:00")
      (sql r"SELECT CURRENT_TIMESTAMP, date('now'); INSERT INTO stamps (id) VALUES (1); SELECT at FROM stamps")).outputs =
    [Output.bag [[("2026-10-20 12:00:00" : String), ("2026-10-20" : String)]], .done 1, Output.bag [[("2026-10-20 12:00:00" : String)]]] := by
  decide +kernel
-- The same script under `Env.default` ends at its first statement.
example : (two.run (sql r"SELECT CURRENT_TIMESTAMP, date('now'); INSERT INTO stamps (id) VALUES (1)")).outputs =
    [.unmodeled clockUnmodeled] := by decide +kernel
example : (two.run (sql r"INSERT INTO stamps (id) VALUES (1)")).outputs = [.unmodeled clockUnmodeled] := by decide +kernel

-- The counters: a write of the run sets them under `Env.default`, a read before any write ends
-- the run, and a new connection knows each counter as 0.
example : (two.run (sql r"INSERT INTO n VALUES (7); SELECT last_insert_rowid(), changes()")).outputs =
    [.done 1, Output.bag [[1, 1]]] := by decide +kernel
example : (two.run (sql r"SELECT changes()")).outputs = [.unmodeled (counterUnknownReason .changes)] := by
  decide +kernel
example : (two.run (env := Env.newConnection) (sql r"SELECT changes(), total_changes(), last_insert_rowid()")).outputs =
    [Output.bag [[0, 0, 0]]] := by decide +kernel
example : Env.newConnection.counters = Counters.newConnection ∧ Env.default.counters = {} := ⟨rfl, rfl⟩
-- A clock and counters together: the fields of `Env` are independent.
example : (two.run (env := { clockAt "2026-10-20 12:00:00" with counters := Counters.newConnection })
      (sql r"SELECT changes(), CURRENT_TIMESTAMP")).outputs = [Output.bag [[0, ("2026-10-20 12:00:00" : String)]]] := by
  decide +kernel

-- The laws of runs: `Script.run_env` for a script without clock reads, `Sql.run_env` for a
-- program, and the S2 laws over the new `Run`.
example (env : Env) : two.run (sql r"SELECT a FROM t ORDER BY a") env = two.run (sql r"SELECT a FROM t ORDER BY a") :=
  Script.run_env _ two env (by decide +kernel) (by decide +kernel)
example (env : Env) : insertWhenTwo.run two env = insertWhenTwo.run two :=
  Sql.run_env _ two env (by decide +kernel) (by decide +kernel)
example (env : Env) : two.run (sql r"INSERT INTO n VALUES (7); SELECT last_insert_rowid()") env =
    two.run (sql r"INSERT INTO n VALUES (7); SELECT last_insert_rowid()") :=
  Script.run_env _ two env (by decide +kernel) (by decide +kernel)
example (p q : Script) : two.raw.run (p ++ q) = (two.raw.run p).andThen (q.runOn ·) := Database.Raw.run_append two.raw p q
example (q : Script)
    (modeledLater : ∀ output ∈ ((two.run (sql r"DELETE FROM n")).db.run q).outputs, output.endsRun = false) :
    (two.run (sql r"DELETE FROM n" ++ q)).outputs =
    (two.run (sql r"DELETE FROM n")).outputs ++ ((two.run (sql r"DELETE FROM n")).db.run q).outputs :=
  Script.run_append two _ q (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) modeledLater
example : (failsSecond.runUntilError two).outputs = [.done 1, .error 19] := by decide +kernel

/-- Use the first row of an unordered read to choose a write. Read back the stored value. -/
private def copyFirst : Sql (Option Value) := do
  let .ok ([first] :: _) ← query (sql r"SELECT a FROM t") | pure none
  let _ ← send (sql r"INSERT INTO n VALUES ($first)")
  single (sql r"SELECT a FROM n")

-- Either row can come first. The reply to the last read must follow the matching write.
example : ∃ result, copyFirst.Branch none 0 two.raw.connection result ∧
    result.replies = [.rows [[1], [2]], .done 1, .rows [[1]]] ∧ result.value = some (some 1) := by
  refine ⟨_, Sql.Branch.continued_own (selected := .rows [[1], [2]]) (by rfl)
    (by unfold Reply.Allowed; decide +kernel) (Sql.Branch.actual _ _ _ _), by rfl, by rfl⟩

example : ∃ result, copyFirst.Branch none 0 two.raw.connection result ∧
    result.replies = [.rows [[2], [1]], .done 1, .rows [[2]]] ∧ result.value = some (some 2) := by
  refine ⟨_, Sql.Branch.continued_own (selected := .rows [[2], [1]]) (by rfl)
    (by unfold Reply.Allowed; decide +kernel) (Sql.Branch.actual _ _ _ _), by rfl, by rfl⟩

-- No execution can combine one choice with the other choice's readback.
example : copyFirst.check (fun value state =>
    (state.replies = [.rows [[1], [2]], .done 1, .rows [[1]]] ∧ value = some 1) ∨
    (state.replies = [.rows [[2], [1]], .done 1, .rows [[2]]] ∧ value = some 2))
    (ExecutionContext.initial two Env.default) := by decide +kernel

namespace ConcreteReplyTests
open Belay.Sqlite.Model

/-- Two rows in one tie group. -/
private def tied : Bags.Ranked (List Value) :=
  [Bags.Bag.ofList [[.integer 1], [.integer 2]]]

example : Reply.Allowed (fun _ => False) (.rows tied) (.rows [[.integer 2], [.integer 1]]) := by
  unfold Reply.Allowed Output.Permits
  decide +kernel

example : ¬ Reply.Allowed (fun _ => False) (.rows tied) (.rows [[.integer 1], [.integer 1]]) := by
  unfold Reply.Allowed Output.Permits
  decide +kernel

example : Reply.Allowed (fun _ => False) (.oneOf [tied, []]) (.rows []) :=
  ⟨[], by simp, rfl⟩

example : Reply.Allowed (· = []) (.permitted tied) (.rows []) :=
  Or.inr ⟨[], rfl, rfl⟩

example : Reply.Allowed (fun _ => False) (.permitted tied) (.rows (sampleRows tied)) :=
  Or.inl (arrange_sampleRows tied)

example : ¬ ∃ reply, Reply.Allowed (fun _ => True) (.oneOf []) reply :=
  (Reply.no_sample_iff _ _).mp rfl

example : Reply.sample? (.rows []) = some (.rows []) := rfl
example : Reply.sample? (.done 2) = some (.done 2) := rfl
example : Reply.sample? (.error 19) = some (.error 19) := rfl
example : Reply.sample? (.unmodeled "gap") = none := rfl


/-- Only the first listed row order passes this condition. -/
private def canonicalOnly : Reply → Bool
  | .rows xs => decide (xs = [[.integer 1], [.integer 2]])
  | .done _ | .error _ => false

example : ¬ Reply.Checked (fun _ => False) (fun r => canonicalOnly r = true) (.rows tied) :=
  by decide +kernel

example : Reply.Checked (fun _ => False) (fun r => canonicalOnly r = false) (.oneOf [[]]) :=
  by decide +kernel

example : ¬ Reply.Checked (fun _ => False) (fun _ => True) (.oneOf []) :=
  by decide +kernel

open Belay.Sqlite.Interaction

/-- A second BEGIN fails, but the original transaction can still commit. -/
private def transaction : Belay.Core.Program Interaction.Command (Reply × Reply) := do
  let _ ← Belay.Core.Program.ask (.issue ⟨.begin .plain, []⟩) .done
  let second ← Belay.Core.Program.ask (.issue ⟨.begin .plain, []⟩) .done
  let last ← Belay.Core.Program.ask (.issue ⟨.commit, []⟩) .done
  pure (second, last)

/-- An idle connection at statement zero. -/
private def idle : Interaction.State := ⟨none, 0, {state := {database := {}}}⟩

example : (Interaction.run ⟨.pinned, .execution⟩ transaction idle).events =
    [.request ⟨.begin .plain, []⟩, .response (.done 0),
     .request ⟨.begin .plain, []⟩, .response (.error 1),
     .request ⟨.commit, []⟩, .response (.done 0)] := by rfl

example : Belay.Core.Program.wp (specification ⟨.pinned, .execution⟩) transaction
    (fun replies es t => replies = (.error 1, .done 0) ∧ es.length = 6 ∧ t.index = 3) idle := by
  change Belay.Core.Program.pre (specification ⟨.pinned, .execution⟩) false (.ask (Interaction.Command.issue _) _) _ _
  rw [pre_issue]
  intro first member
  change first ∈ [_] at member
  obtain rfl := List.mem_singleton.mp member
  change Reply.Checked _ _ (.done 0)
  rw [Reply.Checked]
  change Belay.Core.Program.pre (specification ⟨.pinned, .execution⟩) false (.ask (Interaction.Command.issue _) _) _ _
  rw [pre_issue]
  intro second member
  change second ∈ [_] at member
  obtain rfl := List.mem_singleton.mp member
  change Reply.Checked _ _ (.error 1)
  rw [Reply.Checked]
  change Belay.Core.Program.pre (specification ⟨.pinned, .execution⟩) false (.ask (Interaction.Command.issue _) _) _ _
  rw [pre_issue]
  intro last member
  change last ∈ [_] at member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨rfl, rfl, rfl⟩

end ConcreteReplyTests

/-- The scan inserts the maximum rowid first. The index puts NULL first. -/
private def mixedSource : Database := db! r"
  CREATE TABLE s(id INTEGER PRIMARY KEY, x INTEGER);
  CREATE INDEX sx ON s(x);
  CREATE TABLE t(id INTEGER PRIMARY KEY);
  INSERT INTO s(x) VALUES(9223372036854775807),(NULL);"

/-- Observe the write, then read the rowids from its own successor. -/
private def mixedWrite := send (sql r"
  INSERT INTO t(id) SELECT x FROM s;
  SELECT id FROM t ORDER BY id;")

-- The index order is a witness even though the scan needs random allocation.
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
example : ∃ result, mixedWrite.Branch none 0 mixedSource.raw.connection result ∧
    result.replies = [.done 2, .rows [[1], [9223372036854775807]]] := by
  refine ⟨_, Sql.Branch.covered (selected := .done 2) (by rfl)
    (by exact List.mem_cons_self) (by rfl) (Sql.Branch.actual _ _ _ _), by rfl⟩

-- The uncovered scan prevents a uniqueness or total correctness claim.
#guard !mixedWrite.hasOneBranch none 0 mixedSource.raw.connection
example : ¬ mixedWrite.check (fun _ _ => True) (ExecutionContext.initial mixedSource Env.default) := by
  decide +kernel
