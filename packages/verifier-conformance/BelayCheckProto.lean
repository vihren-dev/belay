import Std.Data.HashMap
import VerifierConformance.Tooling.Conformance.Json
import Belay.Sqlite.Model.Finders
import Belay.Sqlite.Translation

/-! A JSONL checker for one observed SQLite statement at a time. Snapshot messages
supply the tables shared by events. Each session can carry the model state across
events for which the recorder omitted a snapshot. -/

open Lean Belay.Sqlite Belay.Sqlite.Model Belay.Sqlite.Model.Conformance

private inductive ParseOut where
  | empty
  | one (stmt : Syntax.Statement)
  | refused (reason : String)

private abbrev SqlCache := Std.HashMap (String × String × String) ParseOut
private abbrev SnapEntry := Except String (Database × List NativeTable)
private abbrev SnapCache := Std.HashMap String SnapEntry

private def parseSqlCached (metaJson : Json) (cache : IO.Ref SqlCache) (rel : Release) (sql : String) : IO ParseOut := do
  let key := (rel.version, rel.sourceId, sql)
  if let some hit := (← cache.get)[key]? then
    return hit
  let out ← match selectGrammar metaJson rel with
    | .error e => pure (.refused e)
    | .ok g =>
      match ← Translation.translate g sql.toUTF8 with
      | .error r => pure (.refused r.message)
      | .ok #[] => pure .empty
      | .ok #[item] => pure (.one item.statement.value)
      | .ok items => pure (.refused s!"multi-statement ({items.size})")
  cache.modify (·.insert key out)
  return out

private def buildDb (metaJson : Json) (sqlCache : IO.Ref SqlCache) (profile : Profile)
    (ddls : List String) (tables : List NativeTable) : IO SnapEntry := do
  for table in tables do
    if let .error reason := checkNativeTable table then return .error reason
  let rel : Release := { version := profile.release, sourceId := profile.sourceId, compileOptions := [] }
  let mut stmts : List Syntax.Statement := []
  for ddl in ddls do
    match ← parseSqlCached metaJson sqlCache rel ddl with
    | .empty => pure ()
    | .one s => stmts := s :: stmts
    | .refused r => return .error s!"schemaSyntax: {r}"
  match resolveSchema profile stmts.reverse with
  | .error (.schemaRestricted r) => return .error s!"schemaRestricted: {r.reason}"
  | .error (.scriptRestricted r) => return .error s!"scriptRestricted: {r.reason}"
  | .error (.schemaPrepareError _ _) => return .error "schemaPrepareError"
  | .ok catalog =>
    let db := databaseOf catalog tables
    if tablesMatch db tables then
      return .ok (db, tables)
    else
      return .error "schemaTablesMismatch"

private structure Event where
  session : String
  resetSession : Option Bool := none
  profile : Profile
  visId : Option String
  snapId : Option String
  afterVisId : Option String
  afterPerId : Option String
  beforeCounters : Counters
  afterCounters : Counters
  beforeTxnOpen : Bool
  afterTxnOpen : Bool
  beforeFk : Bool
  beforeRec : Bool
  sql : String
  parameters : List Model.Value
  clock : Option Int
  obsCode : Nat
  obsRows : List ResultRow
  deriving FromJson

private structure CarriedSession where
  visId : Option String
  visDb : Database
  snapDb : Option Database

private structure Checker where
  metadata : Json
  sql : IO.Ref SqlCache
  snaps : IO.Ref SnapCache
  sessions : IO.Ref (Std.HashMap String CarriedSession)
  snapshotNanos : IO.Ref Nat
  eventNanos : IO.Ref Nat
  snapshotsCount : IO.Ref Nat
  eventsCount : IO.Ref Nat

private def timed (nanos count : IO.Ref Nat) (action : IO Json) : IO Json := do
  let start ← IO.monoNanosNow
  let result ← action
  let elapsed := (← IO.monoNanosNow) - start
  nanos.modify (· + elapsed)
  count.modify (· + 1)
  return result

private def handleSnapshot (c : Checker) (j : Json) : IO Json := timed c.snapshotNanos c.snapshotsCount do
  let parsed := do
    let id ← j.getObjValAs? String "id"
    let profile ← j.getObjValAs? Profile "profile"
    let ddl ← j.getObjValAs? (List String) "ddl"
    let tables ← j.getObjValAs? (List NativeTable) "tables"
    pure (id, profile, ddl, tables)
  match parsed with
  | .error e => return Json.mkObj [("ok", false), ("error", toJson e)]
  | .ok (id, profile, ddl, tables) =>
    let entry ← buildDb c.metadata c.sql profile ddl tables
    c.snaps.modify (·.insert id entry)
    return Json.mkObj [("ok", true)]

private def outOfScope (phase reason : String) : Json :=
  Json.mkObj [("verdict", "outOfScope"), ("phase", toJson phase), ("reason", toJson reason)]

private def decodeError (reason : String) : Json :=
  Json.mkObj [("verdict", "decodeError"), ("reason", toJson reason)]

private def missingPrior : Json :=
  Json.mkObj [("verdict", "notChecked"), ("reason", "missingPriorSnapshot")]

private def priorDb (snaps : SnapCache) (id : String) : Except Json Database :=
  match snaps[id]? with
  | some (.ok (db, _)) => .ok db
  | some (.error r) => .error (outOfScope "state" r)
  | none => .error (decodeError s!"missing snapshot {id}")

private def connectionFor (e : Event) (snaps : SnapCache) (prior : Option CarriedSession) :
    Except Json Connection := do
  let visDb ← match e.visId, prior with
    | none, none => throw missingPrior
    | none, some p => pure p.visDb
    | some id, some p => if p.visId == some id then pure p.visDb else priorDb snaps id
    | some id, none => priorDb snaps id
  let snapDb ← if !e.beforeTxnOpen then pure none else
    match e.snapId with
    | some id => some <$> priorDb snaps id
    | none => match prior.bind (·.snapDb) with
      | some db => pure (some db)
      | none => throw missingPrior
  return { state := { database := visDb, snapshot := snapDb, counters := e.beforeCounters },
           foreignKeys := e.beforeFk, recursiveTriggers := e.beforeRec }

private def matchesSnapshot (snaps : SnapCache) (id : String) (db : Database) : Except Json Bool :=
  match snaps[id]? with
  | some (.ok (_, tables)) => .ok (tablesMatch (observeDatabase db) tables)
  | some (.error r) => .error (outOfScope "state" r)
  | none => .ok false

private def matchesAfter (e : Event) (snaps : SnapCache) (before : Database) (s : SqlState) :
    Except Json Bool := do
  let outcome := s.finish (.success s.database)
  let txnOpen := match outcome with | .pending .. => true | _ => false
  let visOk ← match e.afterVisId with
    | none => pure true
    | some id => if e.visId == some id && s.database == before then pure true
                 else matchesSnapshot snaps id s.database
  let perOk ← match e.afterPerId with
    | none => pure true
    | some id => if !txnOpen && e.afterVisId == some id then pure visOk
                 else matchesSnapshot snaps id outcome.persistedDatabase
  return visOk && perOk && txnOpen == e.afterTxnOpen && s.counters == e.afterCounters

/-- An antisymmetric row order gives the same sorted list for every representative of the bag. -/
private def sortedRows : Bags.Bag ResultRow → List ResultRow :=
  let o := Resolved.rowOrder
  Quotient.lift (fun xs => xs.mergeSort o.le) fun xs ys p =>
    List.Perm.eq_of_pairwise (fun a b _ _ => o.antisymm a b)
      (List.pairwise_mergeSort o.trans o.total xs) (List.pairwise_mergeSort o.trans o.total ys)
      ((List.mergeSort_perm xs o.le).trans (p.trans (List.mergeSort_perm ys o.le).symm))

private def permits : Bags.Ranked ResultRow → List ResultRow → Bool
  | [], rows => rows.isEmpty
  | g :: gs, rows =>
    let n := g.card
    let first := rows.take n
    let same := if n > 8 then sortedRows g == first.mergeSort Resolved.rowOrder.le
                else decide (Bags.Bag.ofList first = g)
    same && permits gs (rows.drop n)

private def certified (stmt : Resolved.Statement) (value : Int) (conn : Connection) (e : Event) : Bool := Id.run do
  let .query q subs := stmt | return false
  let ctx := Resolved.statementContext value (conn.state.counters.view stmt.counterReads)
    e.parameters conn.state.database subs
  let target := [Bags.Bag.ofList e.obsRows]
  if let some root := q.readerRoot? subs ctx then
    let .found cert := root.findCertificate ctx conn.state.database conn.state.snapshot target 64
      | return false
    return root.check ctx conn.state.database conn.state.snapshot cert target
  let some root := q.link? subs | return false
  let .found cert := root.findCertificate ctx conn.state.database conn.state.snapshot target 64
    | return false
  return root.check ctx conn.state.database conn.state.snapshot cert target

private def verdict (name : String) (single : Bool) (reason : Option String := none) : Json :=
  Json.mkObj ([("verdict", toJson name), ("singleOutcome", toJson single)] ++
    reason.toList.map (fun r => ("reason", toJson r)))

private def singleOutcome (out : Output) (noOthers : Bool) : Bool :=
  noOthers && match out with
    | .done _ => true
    | .rows r | .oneOf [r] => r.all (fun g => g.card ≤ 1)
    | _ => false

private def checkOutput (e : Event) (out : Output) (certificate : Unit → Bool) (single : Bool) :
    Except Json Unit := do
  let ok ← match out with
    | .unmodeled r => throw (outOfScope "readiness" r)
    | .done _ => pure (e.obsCode == 0 && e.obsRows.isEmpty)
    | .error code => pure (e.obsCode == code && e.obsRows.isEmpty)
    | .rows r => pure (e.obsCode == 0 && permits r e.obsRows)
    | .oneOf rs => pure (e.obsCode == 0 && rs.any (permits · e.obsRows))
    | .permitted sample =>
      if e.obsCode != 0 then throw (verdict "notAllowed" false "codeMismatch")
      unless permits sample e.obsRows || certificate () do throw (verdict "notDecided" false)
      pure true
  unless ok do throw (verdict "notAllowed" single)

private def checkEvent (e : Event) (snaps : SnapCache) (conn : Connection) (parsed : ParseOut) :
    Except Json (Json × Option CarriedSession) := do
  let (out, next, noOthers, certificate) : Output × Connection × Bool × (Unit → Bool) ← match parsed with
    | .refused r => throw (outOfScope "syntax" r)
    | .empty => pure (.done 0, conn, true, fun () => false)
    | .one stmt =>
      let ctx : ResolveContext := { profile := e.profile, mode := .execution }
      let clock : Option Clock := e.clock.map (fun v _ => v)
      -- The model gives only a reason on refusal. Recover its phase on that path.
      let ended := fun reason =>
        let phase := match resolveStatement ctx conn.resolveState stmt with
          | .error _ => "resolution"
          | .ok (resolved, _) => if (statementClock clock 0 resolved).isNone then "world" else "readiness"
        Except.error (outOfScope phase reason)
      runScriptStepWith ended (fun resolved after value run transition =>
        match ranScriptStep 0 e.parameters conn resolved after value run transition with
        | .ended r => .error (outOfScope "readiness" r)
        | .continued out next others => .ok (out, next, others.isEmpty, fun () => certified resolved value conn e))
        ctx clock 0 conn stmt e.parameters
  let single := singleOutcome out noOthers
  unless ← matchesAfter e snaps conn.state.database next.state do
    throw (verdict "notAllowed" single "postStateMismatch")
  checkOutput e out certificate single
  let carried : CarriedSession := ⟨e.afterVisId, next.state.database, next.state.snapshot⟩
  return (verdict "allowed" single, if noOthers then some carried else none)

private def handleEvent (c : Checker) (j : Json) : IO Json := timed c.eventNanos c.eventsCount do
  let .ok session := j.getObjValAs? String "session" | return decodeError "missing or invalid session"
  let prior := (← c.sessions.get)[session]?
  c.sessions.modify (·.erase session)
  let e ← match fromJson? (α := Event) j with
    | .error reason => return decodeError reason
    | .ok e => pure e
  let snaps ← c.snaps.get
  match connectionFor e snaps (if e.resetSession == some true then none else prior) with
  | .error reply => return reply
  | .ok conn =>
    let rel : Release := { version := e.profile.release, sourceId := e.profile.sourceId, compileOptions := [] }
    let parsed ← parseSqlCached c.metadata c.sql rel e.sql
    match checkEvent e snaps conn parsed with
    | .error reply => return reply
    | .ok (reply, carried) =>
      if let some p := carried then c.sessions.modify (·.insert session p)
      return reply

private def dispatch (c : Checker) (j : Json) : IO Json := do
  match j.getObjValAs? String "kind" with
  | .ok "handshake" =>
    if (j.getObjValAs? Nat "protocol").toOption == some 1 &&
       (j.getObjValAs? String "engine").toOption == some "sqlite" then
      return Json.mkObj [("ok", true), ("protocol", 1), ("engine", "sqlite")]
    return Json.mkObj [("ok", false), ("supportedProtocols", toJson [1]), ("error", "unsupported protocol or engine")]
  | .ok "stats" =>
    return Json.mkObj [("ok", true), ("snapshots", toJson (← c.snapshotsCount.get)),
      ("events", toJson (← c.eventsCount.get)), ("snapshotMs", .num ⟨← c.snapshotNanos.get, 6⟩),
      ("eventMs", .num ⟨← c.eventNanos.get, 6⟩)]
  | .ok "snapshot" => handleSnapshot c j
  | .ok "event" => handleEvent c j
  | _ => return decodeError "unknown message kind"

set_option doc.verso true in
/-- Read JSONL requests from standard input and write one reply per line.
Send {lit}`{"kind":"stats"}` to read cumulative processing times in milliseconds. -/
def main : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let c : Checker := ⟨← loadedMetadata, ← IO.mkRef {}, ← IO.mkRef {}, ← IO.mkRef {},
                      ← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef 0⟩
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let reply ← match Json.parse line with
      | .error e => pure (decodeError e)
      | .ok j => dispatch c j
    output.putStrLn reply.compress
    output.flush
  return 0
