import BelaySqlite

/-! Installed API checks. Use no parser, reference evaluator or host tactics. -/

open BelaySqlite Belay.Sqlite.Model BelayFoundations.Exec

/-- The first alternative at every reached site. -/
def first : World Public := fun _ => 0

/-- Empty storage on a fresh connection with known counters. -/
def start : Session := { connection := { database := {}, counters := .newConnection } }

/-- Match each reply and the live transaction flag after that reply. The
clock index advances even when SQLite reports an error. -/
def controls (s : Session) : List (Syntax.Statement × Reply × Bool) → Bool
  | [] => s.index == 8
  | (stmt, reply, idle) :: rest =>
    match replay (world first first) (step .pinned ⟨stmt, []⟩ s) with
    | .gap _ => false
    | .value (result, t) =>
      result.reply == reply && t.connection.snapshot.isNone == idle &&
      t.connection.counters == .newConnection && t.index == s.index + 1 && controls t rest

-- Central harness workload p3/transaction-controls. The host continues after errors.
#guard controls start [
  (.commit, .error 1, true), (.begin .plain, .done 0, false),
  (.begin .plain, .error 1, false), (.rollback, .done 0, true),
  (.rollback, .error 1, true), (.begin .plain, .done 0, false),
  (.commit, .done 0, true), (.commit, .error 1, true)]

/-- A foreign key setting reaches publication through step. Only an idle
connection can enable enforcement. Both requests consume one index. -/
def setForeignKeys (s : Session) (expected : Bool) : Bool := Id.run do
  let req : Request := ⟨.pragma (.setting .foreignKeys (some true)), []⟩
  let .value (result, t) := replay (world first first) (step .pinned req s) | return false
  return result.reply == .done 0 && t.index == s.index + 1 &&
    t.connection == { s.connection with foreignKeys := expected }

#guard setForeignKeys start true
#guard setForeignKeys { start with connection.snapshot := some {} } false

/-- Preparation rejects an unknown name before execution. Preserve the
live transaction and advance the index for the error reply. -/
def prepareFailure : Bool := Id.run do
  let s := { start with connection.snapshot := some {}, index := 5 }
  let req : Request := ⟨.select [.expression (.identifier (.ofString "missing") .none) none "missing"]
    none [] none [] [] none none, []⟩
  let .value (result, t) := replay (world first first) (step .pinned req s) | return false
  let .prepareError (.expression (.noSuchColumn _)) _ _ := result.origin | return false
  return result.reply == .error 1 && t.connection == s.connection && t.index == 6

#guard prepareFailure

/-- Unsupported syntax produces a gap with the statement index, the
resolver path and the SQL author's guidance from the restriction registry. -/
def restrictionMessage : Bool := Id.run do
  let issue : NodeRestriction := ⟨[2, 1], .rowidName⟩
  let program := beforeExecution { start with index := 4 } (.restricted issue [] .empty)
  let .gap message := replay (world first first) program | return false
  return message.contains "statement 4" && message.contains "[2, 1]" &&
    message.contains issue.kind.message

#guard restrictionMessage

namespace Slots

/-- A one-column source for both INSERT SELECT and indexed subqueries. -/
def source : Syntax.SelectBody :=
  { columns := [.expression (.parameter 7) none "?7"], source := none, joins := [],
    filter := none, groupBy := [], orderBy := [], limit := none, offset := none }

-- Each clause can require more bindings than the preceding clauses.
#guard parameterWidth (.insert (name! "t") none [[.parameter 4], [.parameter 1]] []) == some 4
#guard parameterWidth (.insert (name! "t") none [[.parameter 2]]
  [⟨none, .update [(name! "x", .parameter 6)] (some (.parameter 3))⟩]) == some 6
#guard parameterWidth (.insertSelect (name! "t") none source []) == some 7
#guard parameterWidth (.insert (name! "t") none [[.parameter 2]] [] none
  [.expression (.parameter 8) none "?8"]) == some 8
#guard parameterWidth (.update (name! "t") [(name! "x", .parameter 3)]
  (some (.parameter 5))) == some 5
#guard parameterWidth (.delete (name! "t") (some (.parameter 4))) == some 4
#guard parameterWidth (.delete (name! "t") none
  [.expression (.subquery 0) none "(SELECT ?7)"] [source.query]) == some 7
#guard parameterWidth (.update (name! "t") [(name! "x", .parameter 2)] none
  [.expression (.parameter 0) none "?0"]) == none

-- Width is a property of the written syntax, even for rejected schema expressions.
#guard parameterWidth (.createView (name! "v") false none source.query) == some 7
#guard parameterWidth (.createIndex (name! "i") false (name! "t")
  [⟨.parameter 3, false⟩] (some (.parameter 2))) == some 3
#guard parameterWidth (.createTable (name! "t") [⟨name! "x", none, []⟩]
  [.check (.parameter 4) "?4"]) == some 4
#guard parameterWidth (.addColumn (name! "t")
  ⟨name! "x", none, [.default (.parameter 5) "?5"]⟩) == some 5
#guard parameterWidth (.createTrigger (name! "tr") false .after .insert (name! "t")
  (some (.parameter 2)) [.delete (name! "u") (some (.parameter 9))]) == some 9

end Slots

/-- One binary decision for the illustrative operator below. -/
def site : Decision := ⟨0, 0, 0, 0, 0, 1⟩

/-- Read one public index. Bind one local choice for both projected values.
The other branch lacks support. -/
def operator : Program Ops (Nat × Nat × Nat) :=
  .ask (.read site) fun a =>
  .ask (.choose site) fun b =>
    if b.val = 0 then .ret (a.val, b.val, b.val) else .gap "unsupported alternative"

/-- Both paths share this public decision. -/
def lastIndex : World Public := fun d => Fin.last d.last

example : allowed operator lastIndex (.value (1, 0, 0)) :=
  replay_allowed lastIndex first operator

example : allowed operator lastIndex (.gap "unsupported alternative") :=
  replay_allowed lastIndex lastIndex operator

-- The relation cannot invent an inconsistent second projection.
example : ¬ allowed operator lastIndex (.value (1, 0, 1)) := by
  rintro ⟨_, rfl, _, ⟨b, _, rfl⟩, tail⟩
  change allowed (if b.val = 0 then .ret (_, b.val, b.val) else .gap _) _ _ at tail
  split at tail
  · change End.value (_, b.val, b.val) = End.value (1, 0, 1) at tail
    rename_i zero
    rw [zero] at tail
    contradiction
  · cases (show End.gap _ = End.value (1, 0, 1) from tail)

/-- Reject missing, out-of-range, reordered, wrong-public and excess answers. -/
def invalid (log : List Answer) : Bool := (validate lastIndex operator log).isNone

#guard invalid [⟨.read site, 1⟩]
#guard invalid [⟨.read site, 1⟩, ⟨.choose site, 2⟩]
#guard invalid [⟨.choose site, 0⟩, ⟨.read site, 1⟩]
#guard invalid [⟨.read site, 0⟩, ⟨.choose site, 0⟩]
#guard invalid [⟨.read site, 1⟩, ⟨.choose site, 0⟩, ⟨.choose site, 0⟩]
#guard validate lastIndex operator [⟨.read site, 1⟩, ⟨.choose site, 1⟩] ==
  some (.gap "unsupported alternative")

/-- Use the P2 parameter fixture to exercise a synthetic execution rule.
This tests the extension boundary without claiming SELECT support. -/
def parameter : Request :=
  { written := .select [.expression (.parameter 1) none "?1"] none [] none [] [] none none
    values := [.integer 2] }

/-- Pass the shared choice through publication with the checked input. -/
def extension : Evaluate := fun f => do
  let (a, b, c) ← operator
  return .rows [f.values ++ [.integer a, .integer b, .integer c]] f.connection.database

/-- A valid receipt can preserve a gap or deliver a response. -/
def checkExtension : Bool := Id.run do
  let ok := capture .pinned parameter start extension lastIndex first
  let stop := capture .pinned parameter start extension lastIndex lastIndex
  let some (.value (answer, t)) := ok.check | return false
  let some (.gap _) := stop.check | return false
  let .gap message := replay (world first first) (step .pinned parameter { start with index := 7 })
    | return false
  if !message.contains "Statement 7" || !message.contains "Evaluate" then return false
  return answer.reply == .rows [[.integer 2, .integer 1, .integer 0, .integer 0]] && t.index == 1

#guard checkExtension

/-- Run a synthetic observer after the statement's external input checks. -/
def inspectInput (s : Session) (expr : Syntax.Expr) : Option Reply :=
  let written := Syntax.Statement.select [.expression expr none "v"] none [] none [] [] none none
  let inspect : Evaluate := fun f => .ret (.rows [[.integer f.now]] f.connection.database)
  (observation (replay (world first first) (step .pinned ⟨written, []⟩ s inspect))).map Prod.fst

#guard inspectInput start (.call "changes" []) == some (.rows [[.integer 0]])
#guard inspectInput { start with connection.counters := {} } (.call "changes" []) == none
#guard inspectInput start (.currentTime "CURRENT_DATE") == none
#guard inspectInput { start with index := 5, clock := some fun n => 10 + n }
  (.currentTime "CURRENT_DATE") == some (.rows [[.integer 15]])

/-- A FAIL conflict keeps earlier rows and counts. ROLLBACK then restores
the old image without resetting the counters or the host index. -/
def failedWrite : Bool := Id.run do
  let db : Database := { rows := [[]] }
  let (reply, c) := ({ start.connection with snapshot := some {} }).publish
    (.error .constraintFail db { changes := some 2, total := 2, lastRowid := some 9 })
  let .value (result, t) := replay (world first first) (step .pinned ⟨.rollback, []⟩ (start.advance c))
    | return false
  return reply == .error 19 && c.database == db && result.reply == .done 0 &&
    t.connection.database == {} && t.index == 2 &&
    t.connection.counters == ⟨some 2, some 2, some 9⟩

#guard failedWrite

/-- Run the parameter fixture through the public host twice. Pass the first
reply into the next binding to check continuation and statement identity. -/
def boundClient : Belay.Sqlite.Sql Nat :=
  .exec parameter.written parameter.values fun
    | .rows [[.integer x]] =>
      .exec parameter.written [.integer (x + 1)] fun
        | .rows [[.integer y]] => .pure y.toNat
        | .rows _ | .done _ | .error _ => .pure 0
    | .rows _ | .done _ | .error _ => .pure 0

/-- Check the installed evaluator and the empty-log replay of both
parameterized SELECTs. Neither call asks for a decision. -/
def checkBindings : Bool := Id.run do
  let tree := Host.program .pinned boundClient start
  let some (.value (.answered a _ s (.answered b _ t (.done x final)))) := validate first tree [] | return false
  return a.values == [.integer 2] && b.values == [.integer 3] && s.index == 1 && t.index == 2 &&
    x == 3 && final.index == 2 && final.connection == start.connection

#guard checkBindings

/-- Use the partial operator from this fixture. A covered response and
a stopped request coexist. Each log must check against its own branch.
An extra answer or a missing answer must invalidate the replay. -/
def checkPartial : Bool := Id.run do
  let client : Belay.Sqlite.Sql Unit := .exec parameter.written parameter.values fun _ => .pure ()
  let tree := Host.program .pinned client start extension
  let ok := record (world lastIndex first) tree
  let stop := record (world lastIndex lastIndex) tree
  let some (.value (.answered _ r s (.done () t))) := validate lastIndex tree ok | return false
  let some (.value (.stopped q before why)) := validate lastIndex tree stop | return false
  return r.reply == .rows [[.integer 2, .integer 1, .integer 0, .integer 0]] &&
    s.index == 1 && t.index == 1 && before.index == 0 && q.values == parameter.values &&
    why == "unsupported alternative" && (validate lastIndex tree (ok ++ stop)).isNone &&
    (validate lastIndex tree stop.dropLast).isNone

#guard checkPartial
