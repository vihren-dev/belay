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
  -- Keep seeds 0 through 127 unchanged. Higher bits vary the surrounding
  -- reads and writes while the first seven still choose the original family.
  let other := if reader == 1 then 2 else (1 : Int)
  let point := (sql r"SELECT y FROM d WHERE rowid=?") (.integer (1 + (seed / 128) % 3))
  let before := match (seed / 128) % 4 with
    | 0 => []
    | 1 => calls 1 point
    | 2 => calls 1 (sql r"BEGIN; UPDATE d SET x=99 WHERE y=1") ++
        calls 2 point ++ calls 1 (sql r"ROLLBACK")
    | _ => calls 1 (sql r"BEGIN; DELETE FROM d WHERE y=2; COMMIT")
  let after := match (seed / 512) % 4 with
    | 0 => []
    | 1 => calls other point
    | 2 => calls 1 (sql r"SELECT count(*) FROM d")
    | _ => calls 1 point ++ calls 2 point
  let repeated := if seed.testBit 11 then calls reader probe else []
  let first := calls reader probe
  let start := calls 1 (source ++ extra ++ copy)
  let middle := if seed.testBit 12 then before ++ first else first ++ before
  let finish := if seed.testBit 13 then after ++ calls 1 action else calls 1 action ++ after
  return start ++ middle ++ finish ++ calls 1 probe ++ repeated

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

/-- A coverage gap leaves the program unverified. A mismatch fails the comparison. -/
private inductive Issue where
  | gap (reason : String)
  | mismatch (reason : String)

/-- Retain the gap label when a required complete case fails. -/
private instance : ToString Issue where
  toString
    | .gap reason => s!"Coverage gap. {reason}"
    | .mismatch reason => reason

/-- Enumerate every remaining assignment. A stale witness is a test failure. -/
private def expand (path : Path RowCandidate) : Except Issue (List (Path SqliteSystem)) := do
  let (trace, c) := path
  let some states := LayoutAssignment.expand c.components c.system 4096
    | throw (.mismatch "Cannot reconstruct the delayed layouts.")
  return states.map (trace, ·)

/-- List ordinary outcomes independently of the dispatcher's conversion to candidates. -/
private def ordinary (index : Nat) (call : Call) (path : Path SqliteSystem) :
    Except Issue (List (Path SqliteSystem)) := do
  let (id, stmt, params) := call
  let (trace, sys) := path
  match (sys.sessionCoverage id runContext none index stmt params true).1 with
  | .ended reason => throw (.gap s!"Ordinary call {index}. {reason}")
  | .continued out next rest =>
    return (out :: trace, next) :: rest.map fun x => (x.output :: trace, x.next)

/-- Use production search. For the fault check only, omit the dependency
between a read's answer and the assignment that supplies its successor. -/
private def search (index : Nat) (call : Call) (skipLink : Bool) (path : Path RowCandidate) :
    Except Issue (List (Path RowCandidate)) := do
  let (id, stmt, params) := call
  let (trace, c) := path
  let result := c.search id none runContext none index stmt params 4096
  if let some reason := result.gap then throw (.gap s!"Search call {index}. {reason}")
  return result.replies.flatMap fun (out, next) =>
    if skipLink then result.replies.map fun (_, other) => (out :: trace, other)
    else [(out :: trace, next)]

/-- Test inclusion of complete histories with their own successors. -/
private def subset (xs ys : List (Path SqliteSystem)) : Bool :=
  xs.all fun (t, s) => ys.any fun (u, r) => t == u && sameSystem s r

/-- Check each prefix against {name}`SqliteSystem.sessionCoverage`. For the
deliberate fault, require a spurious pair with legal individual projections. -/
private def check (inputs : List Call) (fault : Bool) (peer : Bool := true) : Except Issue Unit := do
  let start ← (SqliteSystem.empty.openConnection 1 (some "db")).mapError Issue.mismatch
  let start ← if peer then (start.openConnection 2 (some "db")).mapError Issue.mismatch else pure start
  let mut delayed := false
  let mut expected : List (Path SqliteSystem) := [([], start)]
  let mut frontier : List (Path RowCandidate) := [([], { system := start })]
  for call in inputs, index in [:inputs.length] do
    let skipLink := fault && index + 1 == inputs.length
    expected := (← expected.mapM (ordinary index call)).flatten
    frontier := (← frontier.mapM (search index call skipLink)).flatten
    delayed := delayed || frontier.any (fun x => !x.2.components.isEmpty)
    let actual := (← frontier.mapM expand).flatten
    if expected.any (fun (t, _) => t.head? matches some (.permitted _) | some (.unmodeled _)) then
      throw (.gap s!"Incomplete observation at call {index}.")
    if expected.isEmpty || !subset expected actual then
      throw (.mismatch s!"Missing successor at call {index}.")
    if skipLink then
      if subset actual expected || !actual.all (fun (t, s) =>
          expected.any (·.1 == t) && expected.any (sameSystem s ·.2)) then
        throw (.mismatch "The fault must add a spurious pair with legal projections.")
    else if !subset actual expected then
      throw (.mismatch s!"Spurious successor at call {index}.")
  unless delayed do throw (.mismatch "The generated copy did not exercise delayed assignments.")

/-- Compare {name}`RowCandidate.search` with ordinary execution for consecutive seeds.
Report every incomplete program. Fail immediately for an incorrect history. -/
def compareSeeds (first count : Nat) : IO Nat := do
  let mut gaps := 0
  for seed in [first:first + count] do
    match check (program seed) false with
    | .ok _ => pure ()
    | .error (.gap reason) =>
      IO.println s!"Gap at seed {seed}. {reason}"
      gaps := gaps + 1
    | .error (.mismatch reason) =>
      throw (IO.userError s!"Mismatch at seed {seed}. {reason}")
  return gaps

/- The original seed range must remain complete. -/
#eval show IO Unit from do
  unless (← compareSeeds 0 128) == 0 do throw (IO.userError "Incomplete seed range.")
  let probe := calls 1 (sql r"CREATE TABLE s(x); INSERT INTO s VALUES(1),(2);
    CREATE TABLE d AS SELECT x FROM s; SELECT x FROM d WHERE rowid=1")
  IO.ofExcept (check probe true)

/-- Check LayoutAssignment.expand on independent copies. Confirm equality
then a partial observation without mixing in a third pair. Check that the
finite joint component preserves the entire pair after regrouping. -/
private def jointCopies : Bool := Id.run do
  let setup := SqliteProgram.onConnection 1 (sql r"CREATE TABLE people(name TEXT);
    INSERT INTO people VALUES('Alice'), ('Bob'), ('Carol');
    CREATE TEMP TABLE a AS SELECT * FROM people ORDER BY name;
    CREATE TEMP TABLE b AS SELECT * FROM people ORDER BY name")
  let .ok base := SqliteSystem.empty.openConnection 1 (some "db") | return false
  let s := (setup.run base).system
  let a : RowLocation := ⟨.live 1 .temp, name! "a"⟩
  let b : RowLocation := ⟨.live 1 .temp, name! "b"⟩
  let some rows := a.read s | return false
  let assignment := Bags.Assignment.fresh 1 (rows.map Row.values)
  let ca : SqliteComponent := .permutation ⟨assignment, [a]⟩
  let cb : SqliteComponent := .permutation ⟨assignment, [b]⟩
  let some all := LayoutAssignment.expand [ca, cb] s 36 | return false
  if (LayoutAssignment.expand [ca, cb] s 35).isSome then return false
  if (LayoutAssignment.expand [ca, ca] s 36).isSome then return false
  let some reversed := LayoutAssignment.expand [cb, ca] s 36 | return false
  let pair := fun sys => (a.read sys, b.read sys)
  if (all.map pair).eraseDups.length != 36 || !(reversed.map pair).isPerm (all.map pair) then return false
  let equal := all.filter fun sys => (a.read sys).bind List.head? == (b.read sys).bind List.head?
  if equal.length != 12 then return false
  let alice := equal.filter fun sys => (a.read sys).bind List.head? == rows.head?
  if alice.length != 4 then return false
  let patches := equal.map fun sys =>
    [LayoutChange.mk a rows ((a.read sys).getD []), LayoutChange.mk b rows ((b.read sys).getD [])]
  let joint := SqliteComponent.alternatives patches
  let first := fun (xs : LayoutAssignment) => xs.head?.bind fun x => x.after.head?
  if (joint.tryRestrict 11 (fun _ => false)).isSome then return false
  let some [] := joint.tryRestrict 12 (fun _ => false) | return false
  let some observations := joint.tryObserve 12 first | return false
  if observations.length != 12 || (observations.map Prod.fst).eraseDups.length != 3 then return false
  let some restricted := joint.tryRestrict 12 (fun xs => first xs == rows.head?) | return false
  let some patch := restricted.head? | return false
  if joint.tryValidate 12 patch != some true then return false
  let some [x, _] := restricted.head? | return false
  let some [_, y] := (patches.find? fun xs => first xs != rows.head?) | return false
  if joint.tryValidate 12 [x, y] != some false then return false
  let some edited := joint.tryTransform 12 List.reverse | return false
  let some swapped := LayoutAssignment.expand [.alternatives edited] s 12 | return false
  if !(swapped.map pair).isPerm (equal.map pair) then return false
  let some kept := LayoutAssignment.expand [.alternatives restricted] s 4 | return false
  let stale : LayoutChange := ⟨a, [], rows⟩
  return (kept.map pair).isPerm (alice.map pair) && (LayoutAssignment.rebuild [stale] s).isNone

#guard jointCopies

/-- Check RowCandidate.search keeps two independent free copies compact
and conditions each one on its own point observations. -/
private def twoCopies : Bool := Id.run do
  let .ok initial := SqliteSystem.empty.openConnection 1 (some "db") | return false
  let mut c : RowCandidate := { system := initial }
  let setup := sql r"CREATE TABLE s(x);
    INSERT INTO s VALUES(1),(2),(3),(4),(5),(6),(7),(8);
    CREATE TEMP TABLE extra(y); INSERT INTO extra VALUES (42);
    CREATE TEMP TABLE a AS SELECT x FROM s;
    CREATE TEMP TABLE b AS SELECT x FROM s"
  for (stmt, _) in setup.statements do
    let result := c.search 1 none runContext none 0 stmt [] 1
    let [(.done _, next)] := result.replies | return false
    if result.gap.isSome then return false
    c := next
  if c.components.length != 2 then return false
  let unrelated := sql r"SELECT (SELECT count(*) FROM s); SELECT x + 1 FROM s WHERE x=1"
  for (stmt, _) in unrelated.statements do
    let result := c.search 1 none runContext none 0 stmt [] 1
    let [(_, next)] := result.replies | return false
    if result.gap.isSome || result.work.resolutions != 0 || next.components.length != 2 then return false
    c := next
  let writes := sql r"
    UPDATE extra SET y=(SELECT count(*) FROM s);
    DELETE FROM extra WHERE y=8"
  for (stmt, _) in writes.statements do
    let result := c.search 1 none runContext none 0 stmt [] 1
    let [(.done 1, next)] := result.replies | return false
    if result.gap.isSome || result.work.resolutions != 0 || next.components.length != 2 then return false
    c := next
  let dependent := sql r"SELECT (SELECT x FROM a WHERE rowid=1);
    UPDATE a SET x=1; DELETE FROM b WHERE x=3;
    UPDATE s SET x=(SELECT x FROM a WHERE rowid=1)"
  for (stmt, _) in dependent.statements do
    let result := c.search 1 none runContext none 0 stmt [] 1
    if result.gap.isNone || result.work.resolutions == 0 then return false
  let query := sql r"SELECT x FROM a WHERE rowid=1; SELECT x FROM b WHERE rowid=1;
    SELECT x FROM a WHERE rowid=1; SELECT x FROM b WHERE rowid=1"
  for (stmt, _) in query.statements, n in [2, 5, 2, 5], expected in [8, 8, 1, 1] do
    let result := c.search 1 none runContext none 0 stmt [] expected
    if result.gap.isSome || result.replies.length != expected then return false
    let some (_, next) := result.replies.find? (·.1 == Output.bag [[.integer n]]) | return false
    c := next
  return true

#guard twoCopies

/-- Check {name}`RowGroup.probe` and {name}`RowGroup.patchTo` by pinning
a different full payload in both physical images while a second
connection and committed file precede the target. Probing must preserve
the same ordering as full reconstruction. -/
private def probeOrder : Bool := Id.run do
  let setup := SqliteProgram.onConnection 1 (sql r"CREATE TABLE d(x); INSERT INTO d VALUES(1),(2)")
  let .ok initial := SqliteSystem.empty.openConnection 1 (some "first") | return false
  let .ok peer := (setup.run initial).system.openConnection 2 (some "other") | return false
  let s := (SqliteProgram.onConnection 2 (sql r"CREATE TABLE unrelated(y)") |>.run peer).system
  let current : RowLocation := ⟨.live 1 .main, name! "d"⟩
  let file : RowLocation := ⟨.file "first", name! "d"⟩
  let group : RowGroup := ⟨Bags.Assignment.fresh 1 [[.integer 1], [.integer 2]], [current, file]⟩
  let some (t, _) := group.probe s 1 (some [.integer 2]) | return false
  let some [first, second] := current.read t | return false
  return first.values == [.integer 2] && second.values == [.integer 1] &&
    file.read t == current.read t && s.handles.map Prod.fst == t.handles.map Prod.fst &&
    s.files.map Prod.fst == t.files.map Prod.fst

#guard probeOrder

/-- Copy the two first names without inspecting either. Test whether they
are equal, then read each name on the same pair of source layouts. -/
private def reads : Script := sql r"INSERT INTO x SELECT name FROM a WHERE rowid=1;
    INSERT INTO y SELECT name FROM b WHERE rowid=1;
    SELECT x.name=y.name FROM x JOIN y;
    SELECT name FROM a WHERE rowid=1;
    SELECT name FROM b WHERE rowid=1"

/-- Compare {name}`RowCandidate.search` on three rows with ordinary SQL, including
an indirect write which forces fallback. Check {name}`Resolved.Statement.indirectLocal`
for a cascading delete with and without a private trigger target. -/
private def checkCorrelatedWrites : IO Unit := do
  let setup := sql r"CREATE TABLE people(name TEXT,age INTEGER);
      INSERT INTO people VALUES('Alice',1),('Bob',1),('Carol',2);
      CREATE TEMP TABLE a AS SELECT * FROM people;
      CREATE TEMP TABLE b AS SELECT * FROM people;
      CREATE TABLE x(name TEXT); CREATE TABLE y(name TEXT)"
  IO.ofExcept (check (calls 1 (setup ++ reads)) false)
  let trigger := sql r"CREATE TEMP TRIGGER extra AFTER INSERT ON x BEGIN
        INSERT INTO y VALUES(new.name); END;
        INSERT INTO x SELECT name FROM a WHERE rowid=1"
  IO.ofExcept (check (calls 1 (setup ++ trigger)) false)

  let keys := sql r"PRAGMA foreign_keys=ON;
      CREATE TABLE parent(i INTEGER PRIMARY KEY);
      CREATE TABLE child(i REFERENCES parent(i) ON DELETE CASCADE);
      INSERT INTO parent VALUES(1); INSERT INTO child VALUES(1)"
  let trigger := sql r"CREATE TEMP TRIGGER audit AFTER DELETE ON child BEGIN
        UPDATE a SET age=old.i WHERE name='Carol'; END"
  let remove := sql r"DELETE FROM parent WHERE i=1"
  let observe := sql r"SELECT age FROM a WHERE rowid=1"
  IO.ofExcept (check (calls 1 (setup ++ keys ++ trigger ++ remove ++ observe)) false)
  let [(stmt, _)] := remove.statements | throw (IO.userError "Expected one DELETE.")
  for (program, expected) in [(setup ++ keys, true), (setup ++ keys ++ trigger, false)] do
    let start ← IO.ofExcept (SqliteSystem.empty.openConnection 1 (some "db"))
    let sys := (SqliteProgram.onConnection 1 program |>.run start).system
    let some (h, p) := sys.activeProgram 1 none runContext stmt
      | throw (IO.userError "Cannot resolve the cascading DELETE.")
    let plan := p.livePlan h
    let .delete _ _ _ _ (some rules) := plan.statement
      | throw (IO.userError "Expected foreign key rules.")
    unless rules.keys && plan.statement.indirectLocal
        (h.session.state.database.map Model.Database.catalog) plan.slot == expected do
      throw (IO.userError "Only the trigger reaches the private schema.")

#eval checkCorrelatedWrites

/-- RowCandidate.search probes both input keys without enumerating eight
factorial layouts. The equality result excludes every unequal pair. -/
private def correlatedCopies : Bool := Id.run do
  let .ok initial := SqliteSystem.empty.openConnection 1 (some "db") | return false
  let setup := sql r"CREATE TABLE people(name TEXT,age INTEGER);
    INSERT INTO people VALUES('Alice',1),('Bob',1),('Carol',2),('D',3),('E',4),('F',5),('G',6),('H',7);
    CREATE TEMP TABLE a AS SELECT * FROM people;
    CREATE TEMP TABLE b AS SELECT * FROM people;
    CREATE TABLE x(name TEXT); CREATE TABLE y(name TEXT)"
  let mut c : RowCandidate := { system := initial }
  for (stmt, _) in setup.statements do
    let r := c.search 1 none runContext none 0 stmt [] 1
    let [(.done _, next)] := r.replies | return false
    if r.gap.isSome then return false
    c := next
  let blocked := sql r"INSERT INTO b SELECT * FROM a WHERE rowid=1;
    INSERT INTO x SELECT name FROM a"
  for (stmt, _) in blocked.statements do
    let r := c.search 1 none runContext none 0 stmt [] 8
    if r.gap.isNone || r.work.resolutions == 0 then return false
  let alice := Output.bag [[.text "Alice".toUTF8.data.toList]]
  let expected := [Output.done 1, .done 1, Output.bag [[.integer 1]], alice, alice]
  let mut frontier := [c]
  for (stmt, _) in reads.statements, out in expected, size in [8, 64, 8, 1, 1] do
    let rs := frontier.map fun c => c.search 1 none runContext none 0 stmt [] 8
    if rs.any (fun r => r.gap.isSome || r.work.resolutions != 0) then return false
    frontier := (rs.flatMap (·.replies)).filterMap fun (o, next) => if o == out then some next else none
    if frontier.length != size || frontier.any (·.components.length != 2) then return false
  return true

#guard correlatedCopies

/-- Compare {name}`RowCandidate.search` with ordinary execution after each
catalog edit and then observe the physical rows of both rebuilt tables. -/
private def checkRebuild : IO Unit := do
  let setup := sql r"CREATE TABLE a(id TEXT PRIMARY KEY, v TEXT);
      CREATE TABLE b(id TEXT PRIMARY KEY, v TEXT);
      INSERT INTO a VALUES('c','1'),('a','2'),('b','3');
      INSERT INTO b VALUES('d','4'),('f','5'),('e','6');
      CREATE TABLE na(id TEXT PRIMARY KEY, v TEXT, extra TEXT);
      INSERT INTO na(id,v) SELECT id,v FROM a;
      DROP TABLE a; ALTER TABLE na RENAME TO a;
      CREATE TABLE nb(id TEXT PRIMARY KEY, v TEXT, extra TEXT);
      INSERT INTO nb(id,v) SELECT id,v FROM b;
      DROP TABLE b; ALTER TABLE nb RENAME TO b"
  let read := sql r"SELECT id FROM a WHERE rowid=1; SELECT id FROM b WHERE rowid=1"
  IO.ofExcept (check (calls 1 (setup ++ read)) false false)
  let start ← IO.ofExcept (SqliteSystem.empty.openConnection 1 (some "db"))
  let mut c : RowCandidate := { system := start }
  for (stmt, _) in setup.statements do
    let r := c.search 1 none runContext none 0 stmt [] 2
    let [(.done _, next)] := r.replies | throw (IO.userError "Expected one shared successor.")
    if r.gap.isSome || r.work.resolutions != 0 then throw (IO.userError "Unexpected expansion.")
    c := next
  unless c.components.length == 2 && (LayoutAssignment.expand c.components c.system 4).any
      (·.length == 4) do throw (IO.userError "Expected two independent pairs.")

  let [(id, h)] := c.system.handles | throw (IO.userError "Missing handle.")
  let changed := { h with session.state.counters.changes := some 999 }
  if c.system.sameContext { c.system with handles := [(id, changed)] } then
    throw (IO.userError "Cannot share different counters.")
  let sensitive := sql r"INSERT INTO b(id,v) SELECT id,v FROM a; DROP TABLE a"
  for (stmt, _) in sensitive.statements do
    let r := c.search 1 none runContext none 0 stmt [] 2
    if r.gap.isNone || r.work.resolutions != 2 then
      throw (IO.userError "A dependent write must examine both components.")

#eval checkRebuild

end ExplorationDifferential

/-- Run a reproducible interval of the differential suite.
Pass the first seed and the number of programs. -/
def main (args : List String) : IO Unit := do
  let [some first, some count] := args.map String.toNat?
    | throw (IO.userError "Expected first seed and program count.")
  if count == 0 then throw (IO.userError "Expected a positive program count.")
  let gaps ← ExplorationDifferential.compareSeeds first count
  IO.println s!"first={first} programs={count} complete={count-gaps} gaps={gaps} mismatches=0"
