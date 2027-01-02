import BelaySqlite.CleanupStatement

set_option doc.verso true

/-! A reply-dependent application on one session. Store the reached
connection with each reply to make intermediate effects observable. -/

namespace BelaySqlite.Cleanup
open Belay.Sqlite.Model BelayFoundations.Exec

/-- Each action sends one statement and receives one public SQLite reply. -/
abbrev Commands : Interface := ⟨Command, fun _ => Reply⟩

/-- A finite host program over the five cleanup commands. -/
abbrev Client := Program Commands Reply

/-- A count is delivered as one row with a single integer cell. -/
def counted (n : Nat) : Reply := .rows [[.integer n]]

/-- Decide whether to commit only after checking the remaining rows.
Both the dry run and an unsuccessful cleanup must roll back. -/
def confirm (dry : Bool) : Client :=
  .ask .count fun left =>
    .ask (if dry || left != counted 0 then .undo else .save) fun _ =>
      Program.query (I := Commands) .count

/-- Delete only when the first count is nonzero, confirm and then read
the count after closing the transaction. -/
def cleanup (dry : Bool) : Client :=
  .ask .start fun _ =>
    .ask .count fun n =>
      if n != counted 0 then .ask .purge fun _ => confirm dry
      else confirm dry

/-- Continue after invalid controls. The repeated deletion observes zero
changes and the first rollback must restore the original rows. -/
def retry : Client := do
  let _ ← Program.query (I := Commands) .save
  let _ ← Program.query (I := Commands) .start
  let _ ← Program.query (I := Commands) .start
  let _ ← Program.query (I := Commands) .purge
  let _ ← Program.query (I := Commands) .purge
  let _ ← Program.query (I := Commands) .undo
  let _ ← Program.query (I := Commands) .undo
  Program.query (I := Commands) .count

/-- The complete trace. A failed SQL control has a response and a successor.
A gap preserves the attempted command and every earlier response. -/
inductive History where
  /-- Last reply selected by the client and the final session. -/
  | done (r : Reply) (s : Session)
  /-- Execution stopped at this request. -/
  | stopped (cmd : Command) (why : String)
  /-- The client itself did not supply a continuation. -/
  | incomplete (why : String)
  /-- A response and the connection on which the client continued. -/
  | response (cmd : Command) (r : Reply) (next : Session) (tail : History)

/-- Replay a client with fixed decisions. Preserve the attempted request on
a gap. Bind the actual successor to the continuation chosen by the reply. -/
def playWith (w : World Ops) (b : Bool) : Client → Session → History
  | .ret r, s => .done r s
  | .gap why, _ => .incomplete why
  | .ask op k, s =>
    match replay w (step .pinned (request b op) s evaluate) with
    | .gap why => .stopped op why
    | .value (result, t) => .response op result.reply t (playWith w b (k result.reply) t)

/-- A concrete sample. All five commands in the sessions schema have
exactly one end, so the first schedule suffices for this client. -/
def play (b : Bool) (p : Client) (s : Session) : History :=
  playWith (world (fun _ => 0) (fun _ => 0)) b p s

end BelaySqlite.Cleanup
