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
  let .gap _ := replay (world first first) (step .pinned parameter start) | return false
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
