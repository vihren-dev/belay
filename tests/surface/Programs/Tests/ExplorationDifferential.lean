import Belay

set_option doc.verso true
set_option sql.orderWarnings false

/-! Compare RowCandidate.search with SqliteSystem.sessionCoverage after each generated SQL call.
Pair each trace with its successor to detect lost dependencies between answers and states. -/
namespace ExplorationDifferential
open Belay.Sqlite Belay.Sqlite.Model

/-- Each call fixes its connection, SQL statement and bindings. -/
private abbrev Call := Int × Syntax.Statement × List Value

/-- Add connection tags to every statement in a script. -/
private def calls (id : Int) (script : Script) : List Call :=
  script.statements.map (id, ·)

/-- A seed fixes the data, schema, connection, transaction and point observations.
Keep at most three rows per copy so ordinary execution can list every order. -/
private def program (seed : Nat) : List Call := Id.run do
  let value := Value.integer (Int.ofNat (seed % 97))
  let source := (sql r"CREATE TABLE s(x,y); INSERT INTO s VALUES(?,1),(?,2)") value
    (.integer (if seed % 3 == 0 then seed % 97 else 100))
  let extra := if seed.testBit 0 then sql r"INSERT INTO s VALUES(NULL,3)" else Script.empty
  let copy := if seed.testBit 1 then sql r"CREATE TEMP TABLE d AS SELECT * FROM s"
    else sql r"CREATE TABLE d AS SELECT * FROM s"
  let reader := if seed.testBit 2 then 2 else (1 : Int)
  let probe := if seed.testBit 3 then sql r"SELECT x FROM d WHERE rowid=1"
    else sql r"SELECT y FROM d WHERE rowid=2"
  let action := match (seed / 16) % 8 with
    | 0 => sql r"SELECT count(*) FROM d"
    | 1 => sql r"BEGIN; DELETE FROM d WHERE y=1; ROLLBACK"
    | 2 => sql r"CREATE TABLE e AS SELECT y FROM d; SELECT y FROM e WHERE rowid=1"
    | 3 => sql r"BEGIN; UPDATE d SET x=5 WHERE y=2; COMMIT"
    | 4 => sql r"CREATE TABLE log(y);
        CREATE TEMP TRIGGER audit AFTER DELETE ON d BEGIN INSERT INTO log VALUES(old.y); END;
        DELETE FROM d WHERE y=1; SELECT y FROM log"
    | 5 => sql r"PRAGMA foreign_keys=ON;
        CREATE TABLE parent(y PRIMARY KEY); INSERT INTO parent VALUES(1),(2);
        CREATE TABLE child(y REFERENCES parent(y)); INSERT INTO child SELECT y FROM d WHERE rowid=1"
    | 6 => sql r"BEGIN; CREATE INDEX ix ON d(x); ROLLBACK"
    | _ => sql r"SELECT x,y FROM d ORDER BY rowid"
  return calls 1 (source ++ extra ++ copy) ++ calls reader probe ++ calls 1 action ++ calls 1 probe

/-- Compare every pager field, including locks and invalidation state. -/
private def sameBinding (a b : OpenSchema) : Bool :=
  a.file == b.file && a.opened == b.opened && a.loaded == b.loaded && a.access == b.access &&
  a.version == b.version && a.edited == b.edited

/-- Compare the full direct-call session. The generator never installs prepared
statements, attaches other schemas or changes the default clock function. -/
private def sameHandle (a b : SqliteHandle) : Bool :=
  let x := a.session.state
  let y := b.session.state
  a.statements.isEmpty && b.statements.isEmpty &&
  a.bindings.attached.isEmpty && b.bindings.attached.isEmpty &&
  sameBinding a.bindings.main b.bindings.main && sameBinding a.bindings.temp b.bindings.temp &&
  a.session.foreignKeys == b.session.foreignKeys &&
  a.session.recursiveTriggers == b.session.recursiveTriggers &&
  x.database == y.database && x.snapshot == y.snapshot && x.counters == y.counters &&
  x.triggers == y.triggers && x.schemaChanged == y.schemaChanged

/-- Compare complete committed images and both sessions by identity. -/
private def sameSystem (a b : SqliteSystem) : Bool :=
  a.files.isPerm b.files && a.handles.length == b.handles.length &&
  a.handles.all fun (id, h) => (b.handles.lookup id).any (sameHandle h)

/-- The calls of a program fix the connection tags. Store outputs in reverse order. -/
private abbrev Path (α : Type) := List Output × α

/-- Enumerate every remaining assignment. A stale witness is a test failure. -/
private def expand (path : Path RowCandidate) : Except String (List (Path SqliteSystem)) := do
  let (trace, c) := path
  let some g := c.group | return [(trace, c.system)]
  (Bags.permutationsOf g.assignment.pool).eraseDups.mapM fun pool => do
    let some sys := g.assignment.replaceWitness { g.assignment with pool } g.locations c.system
      | throw "Cannot reconstruct the delayed layouts."
    return (trace, sys)

/-- List ordinary outcomes independently of the dispatcher's conversion to candidates. -/
private def ordinary (index : Nat) (call : Call) (path : Path SqliteSystem) :
    Except String (List (Path SqliteSystem)) := do
  let (id, stmt, params) := call
  let (trace, sys) := path
  match (sys.sessionCoverage id runContext none index stmt params true).1 with
  | .ended reason => throw s!"Ordinary coverage gap. {reason}"
  | .continued out next rest =>
    return (out :: trace, next) :: rest.map fun x => (x.output :: trace, x.next)

/-- Use production search. For the fault check only, omit the dependency
between a read's answer and the assignment that supplies its successor. -/
private def search (index : Nat) (call : Call) (skipLink : Bool) (path : Path RowCandidate) :
    Except String (List (Path RowCandidate)) := do
  let (id, stmt, params) := call
  let (trace, c) := path
  let result := c.search id none runContext none index stmt params 4096
  if let some reason := result.gap then throw s!"Search coverage gap. {reason}"
  return result.replies.flatMap fun (out, next) =>
    if skipLink then result.replies.map fun (_, other) => (out :: trace, other)
    else [(out :: trace, next)]

/-- Test inclusion of complete histories with their own successors. -/
private def subset (xs ys : List (Path SqliteSystem)) : Bool :=
  xs.all fun (t, s) => ys.any fun (u, r) => t == u && sameSystem s r

/-- Check each prefix against {name}`SqliteSystem.sessionCoverage`. For the
deliberate fault, require a spurious pair with legal individual projections. -/
private def check (inputs : List Call) (fault : Bool) : Except String Unit := do
  let start ← SqliteSystem.empty.openConnection 1 (some "db")
  let start ← start.openConnection 2 (some "db")
  let mut delayed := false
  let mut expected : List (Path SqliteSystem) := [([], start)]
  let mut frontier : List (Path RowCandidate) := [([], { system := start })]
  for call in inputs, index in [:inputs.length] do
    let skipLink := fault && index + 1 == inputs.length
    expected := (← expected.mapM (ordinary index call)).flatten
    frontier := (← frontier.mapM (search index call skipLink)).flatten
    delayed := delayed || frontier.any (·.2.group.isSome)
    let actual := (← frontier.mapM expand).flatten
    if expected.any (fun (t, _) => t.head? matches some (.permitted _) | some (.unmodeled _)) then
      throw s!"Incomplete observation at call {index}."
    if expected.isEmpty || !subset expected actual then
      throw s!"Missing successor at call {index}."
    if skipLink then
      if subset actual expected || !actual.all (fun (t, s) =>
          expected.any (·.1 == t) && expected.any (sameSystem s ·.2)) then
        throw "The fault must add a spurious pair with legal projections."
    else if !subset actual expected then
      throw s!"Spurious successor at call {index}."
  unless delayed do throw "The generated copy did not exercise delayed assignments."

/- Cover all action families. The seed in a failure reproduces one program directly. -/
#eval show IO Unit from do
  for seed in [:128] do
    if let .error reason := check (program seed) false then
      throw (IO.userError s!"Run check (program {seed}) false. {reason}")
  let probe := calls 1 (sql r"CREATE TABLE s(x); INSERT INTO s VALUES(1),(2);
    CREATE TABLE d AS SELECT x FROM s; SELECT x FROM d WHERE rowid=1")
  IO.ofExcept (check probe true)

end ExplorationDifferential
