import BelaySqlite.Write

set_option doc.verso true

/-! Run a public SQL program on one connection. The client can act on a
reply, including an SQL error. A gap keeps the attempted request in the
trace and never calls the continuation. -/

namespace BelaySqlite.Host
open Belay.Sqlite.Model BelayFoundations.Exec
open Belay.Sqlite (Sql)

variable {α β : Type}

/-- Give a public application the ordered rows, direct change count or
primary code. For diagnostic tools the history also keeps the original
{name}`Result`. -/
def response : Reply → Belay.Sqlite.Reply
  | .rows rows => .rows rows
  | .done changes => .done changes
  | .error code => .error code

/-- A complete host observation. For example, an unsupported first
request gives a single stop with the initial session. -/
inductive History (α : Type) where
  /-- The client returned a value on this session. -/
  | done (value : α) (final : Session)
  /-- This attempted request produced no reply. Keep the state before it. -/
  | stopped (request : Request) (before : Session) (why : String)
  /-- The reply and successor come from the same statement execution. -/
  | answered (request : Request) (result : Result) (next : Session) (tail : History α)

/-- Return all delivered replies in order. A stopped request contributes
no reply. Use the full history to see its reason. -/
def History.replies : History α → List Belay.Sqlite.Reply
  | .done .. | .stopped .. => []
  | .answered _ r _ tail => response r.reply :: tail.replies

/-- Return the client value together with its final session. A stopped
client has neither a value nor a successful final state. -/
def History.completed : History α → Option (α × Session)
  | .done x s => some (x, s)
  | .stopped .. => none
  | .answered _ _ _ tail => tail.completed

/-- Handle either end of one statement without changing its decisions.
An ordinary bind would lose the attempted request on a gap. -/
def finish : Program Ops α → (End α → Program Ops β) → Program Ops β
  | .ret a, k => k (.value a)
  | .gap why, k => k (.gap why)
  | .ask q next, k => .ask q fun i => finish (next i) k

/-- Compile a whole application for one profile and statement evaluator.
Each answer chooses the next request and carries the session into it.
For example, after a failed COMMIT the client can issue BEGIN. Use
{name}`Write.evaluate` for the integrated reader and writer. -/
def program (profile : Profile) (p : Sql α) (s : Session) (evaluate : Evaluate := Write.evaluate) :
    Program Ops (History α) :=
  match p with
  | .pure a => .ret (.done a s)
  | .exec stmt values k =>
    let q : Request := ⟨stmt, values⟩
    finish (step profile q s evaluate) fun
      | .gap why => .ret (.stopped q s why)
      | .value (r, t) =>
        (program profile (k (response r.reply)) t evaluate).bind fun tail =>
          .ret (.answered q r t tail)

end BelaySqlite.Host
