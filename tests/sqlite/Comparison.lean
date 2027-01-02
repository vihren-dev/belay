import SqliteMigration.Interaction
import BelaySqlite.Exec

set_option doc.verso true

/-! Check Cleanup.play against the reference sampler after every request.
Emit the visible part of each prefix separately for the native comparison.
The initial rows, clients and polarities are the 24 frozen M4 cases. -/

namespace BelaySqlite.Cleanup.Comparison
open Belay.Sqlite.Model
open Belay

/-- Preserve fixture order. The mixed table has equal counts on both sides
of the predicate, so it tests the identities of the surviving rows. -/
private def mixed : List Row :=
  [⟨11,[.integer 100]⟩, ⟨2,[.null]⟩, ⟨8,[.integer 100]⟩, ⟨4,[.null]⟩]

/-- Initial rows and the expected non-NULL and NULL counts. -/
private def fixtures : List (List Row × Nat × Nat) :=
  [([], 0, 0), ([⟨7,[.null]⟩], 0, 1),
   ([⟨2,[.integer 100]⟩, ⟨9,[.integer 100]⟩], 2, 0), (mixed, 2, 2)]

/-- Check the request sequence independently of the observed history.
The zero branch omits DELETE. An invalid control still requires a reply. -/
private def clients (n : Nat) : List (String × Client × List Command) :=
  let first : List Command := [.start, .count] ++ (if n = 0 then [] else [.purge]) ++ [.count]
  [("commit", cleanup false, first ++ [.save, .count]),
   ("dry", cleanup true, first ++ [.undo, .count]),
   ("retry", retry, [.save, .start, .start, .purge, .purge, .undo, .undo, .count])]

/-- Build the initial reference connection independently of the candidate session. -/
private def reference (rows : List Row) : Sqlite.Interaction.State :=
  { index := 0, clock := none, connection := {
      state := { database := .ofTables [(name! "sessions", ⟨schema, rows⟩)], counters := .newConnection }
      foreignKeys := Profile.pinned.foreignKeys, recursiveTriggers := Profile.pinned.recursiveTriggers } }

/-- Includes catalogs, exact row order, saved image, settings, counter
knownness and time. The native oracle cannot expose every one of these. -/
private def agrees (old : Sqlite.Interaction.State) (s : Session) : Bool :=
  let expected := SqliteMigration.view old
  expected.connection == s.connection && expected.index == s.index &&
    expected.clock.isNone && s.clock.isNone

/-- Stable names shared with the independent native trace reader. -/
private def operation : Command → String
  | .start => "begin"
  | .count => "count"
  | .purge => "delete"
  | .save => "commit"
  | .undo => "rollback"

/-- A count must be exactly one integer cell. -/
private def response : Reply → Except String String
  | .rows [[.integer n]] => .ok s!"rows:{n}"
  | .done n => .ok s!"done:{n}"
  | .error n => .ok s!"error:{n}"
  | .rows _ => .error "unexpected result shape"

/-- Record the actual rowid and value. Sort just the native projection. -/
private def cell (r : Row) : Except String String :=
  match r.values with
  | [.null] => .ok s!"{r.rowid}:null"
  | [.integer n] => .ok s!"{r.rowid}:{n}"
  | _ => .error "invalid session cell"

/-- Serialize one prefix after checking the actual transition. -/
private def line (op answer : String) (s : Session) : Except String String := do
  let c := s.connection
  let some t := c.database.table 0 | throw "missing sessions table"
  let ⟨some changes, some total, some last⟩ := c.counters | throw "unknown counter"
  let values ← (t.rows.mergeSort fun a b => a.rowid ≤ b.rowid).mapM cell
  return String.intercalate "\t" [toString s.index, op, answer,
    if c.snapshot.isNone then "1" else "0", toString changes, toString total, toString last,
    if values.isEmpty then "-" else String.intercalate "," values]

/-- Feed the observed command back through the old public interaction path.
A gap on either side or a difference in any intermediate state fails the test. -/
private def compare (b : Bool) (s : Sqlite.Interaction.State) (last : Option Reply) :
    List Command → History → Except String (List String)
  | [], .done reply t =>
    if some reply == last && agrees s t then .ok [] else .error "final answer or state"
  | cmd :: rest, .response actual answer next tail => do
    unless actual == cmd do throw s!"wrong command at {s.index}"
    let q := request b actual
    let old : Sqlite.Interaction.Request := ⟨q.written, q.values⟩
    let .ret r u := (Sqlite.Interaction.sample ⟨.pinned, .execution⟩ s old).outcome
      | throw s!"reference stopped at {s.index}"
    unless SqliteMigration.reply r == answer do throw s!"wrong reply at {s.index}"
    unless agrees u next do throw s!"wrong state at {s.index}"
    let here ← line (operation actual) (← response answer) next
    return here :: (← compare b u (some answer) rest tail)
  | _, .stopped _ why => .error s!"cleanup stopped at {s.index} ({why})"
  | _, .incomplete why => .error s!"client stopped at {s.index} ({why})"
  | _ :: _, .done .. => .error s!"missing response at {s.index}"
  | [], .response .. => .error s!"extra response at {s.index}"

/-- Corrupt only the first matching successor, leaving its reply intact. -/
private def change (target : Command) (edit : BelaySqlite.Connection → BelaySqlite.Connection) :
    History → History
  | .response cmd r s tail =>
    if cmd == target then .response cmd r { s with connection := edit s.connection } tail
    else .response cmd r s (change target edit tail)
  | .done r s => .done r s
  | .stopped cmd why => .stopped cmd why
  | .incomplete why => .incomplete why

/-- Confirm the prefix check detects wrong survivors, a lost saved image,
a counter reset after rollback and omission of a delivered SQL error. -/
private def controls : Bool := Id.run do
  let check (commands : List Command) (h : History) :=
    (compare true (reference mixed) none commands h).isOk
  let [(_, _, save), (_, _, dry), (_, _, again)] := clients 2 | return false
  let start := initial mixed
  let committed := play true (cleanup false) start
  let rolledBack := play true (cleanup true) start
  let retried := play true retry start
  let .response .save (.error 1) _ tail := retried | return false
  return check save committed && check dry rolledBack && check again retried &&
    !check save (change .purge (fun c =>
      { c with database := database [⟨11,[.integer 100]⟩, ⟨8,[.integer 100]⟩] }) committed) &&
    !check save (change .start (fun c => { c with snapshot := none }) committed) &&
    !check save (change .purge (fun c => { c with snapshot := some c.database }) committed) &&
    !check dry (change .undo (fun c => { c with counters := .newConnection }) rolledBack) &&
    !check again tail

/-- Emit the initial observation and every checked response. Test failures
stop evaluation instead of silently shortening the trace. -/
private def run : IO Unit := do
  unless controls do throw <| IO.userError "prefix comparison controls failed"
  for ((rows, revoked, active), i) in fixtures.zipIdx do
    for b in [false, true] do
      for (label, program, commands) in clients (if b then revoked else active) do
        let key := s!"{i}\t{if b then 1 else 0}\t{label}"
        let s := initial rows
        let old := reference rows
        unless agrees old s do throw <| IO.userError s!"{key} initial state"
        let lines := do
          let first ← line "init" "-" s
          return first :: (← compare b old none commands (play b program s))
        match lines with
        | .error err => throw <| IO.userError s!"{key} {err}"
        | .ok entries => for entry in entries do IO.println s!"{key}\t{entry}"

#eval run

end BelaySqlite.Cleanup.Comparison
