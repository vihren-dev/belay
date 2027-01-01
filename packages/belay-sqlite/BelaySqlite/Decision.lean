import BelayFoundations.Core

set_option doc.verso true

/-! Give each SQLite decision an address and a nonempty finite domain.
The address distinguishes two uses of the same syntax, even after rollback. -/

namespace BelaySqlite
open BelayFoundations.Exec

/-- Identify one dynamic decision. Use the same address for repeated public
reads. For a fresh hidden choice, allocate a new address and bind the answer
once for all dependent uses. -/
structure Decision where
  /-- Connection identity assigned by the host. -/
  session : Nat
  /-- Statement index in the session. -/
  statement : Nat
  /-- Invocation within this statement, for example a correlated subquery call. -/
  invocation : Nat
  /-- Syntax occurrence, including the identity of an alias. -/
  occurrence : Nat
  /-- Local decision within this occurrence. -/
  site : Nat
  /-- Largest legal index, inclusive. For two alternatives use 1. -/
  last : Nat
  deriving DecidableEq, Repr

/-- A decision the caller can fix, or a fresh local alternative.
For example, the caller can fix a tie and leave scan order open. -/
inductive Operation where
  /-- Expose the answer in both interpretations. -/
  | read (key : Decision)
  /-- Permit each alternative in the relational interpretation. -/
  | choose (key : Decision)
  deriving DecidableEq, Repr

/-- Decisions visible to a client. The type checks each dynamic bound. -/
abbrev Public : Interface := ⟨Decision, fun d => Fin (d.last + 1)⟩

/-- All operations used by direct execution. -/
abbrev Ops : Interface := ⟨Operation, fun
  | .read d | .choose d => Fin (d.last + 1)⟩

/-- Combine two schedules into one executable world. For example, use the
first alternative at every hidden site to get a reproducible sample. -/
def world (visible hidden : World Public) : World Ops
  | .read key => visible key
  | .choose key => hidden key

/-- Follow one path. A gap carries the reason execution stopped. -/
def replay {α : Type} (w : World Ops) (program : Program Ops α) : End α :=
  run w program

/-- An answer from a replay log, before checking its domain. -/
structure Answer where
  /-- Address, visibility and domain used when the answer was recorded. -/
  operation : Operation
  /-- Index in the domain, starting at zero. -/
  index : Nat
  deriving DecidableEq, Repr

/-- Record every reached question, in execution order, including repeated
reads. A gap closes the log at the point where support ends. -/
def record {α : Type} (w : World Ops) : Program Ops α → List Answer
  | .ret _ | .gap _ => []
  | .ask (.read d) k => ⟨.read d, (w (.read d)).val⟩ :: record w (k (w (.read d)))
  | .ask (.choose d) k => ⟨.choose d, (w (.choose d)).val⟩ :: record w (k (w (.choose d)))

/-- Provisionally interpret an unchecked index at the actual bound. -/
def Decision.decode (d : Decision) (i : Nat) : Fin (d.last + 1) :=
  if h : i ≤ d.last then ⟨i, Nat.lt_succ_of_le h⟩ else 0

/-- Reconstruct a total schedule from candidate answers. Missing or invalid
entries get a provisional zero. The exact log check rejects them if reached. -/
def schedule (log : List Answer) : World Public := fun d =>
  d.decode (((log.find? (·.operation == .choose d)).map (·.index)).getD 0)

/-- Check the complete record in the caller's public world. A mismatch gives
{lean}`(none : Option (End Unit))` for a unit program. A valid gap is a
successful check with a gap as its result. -/
def validate {α : Type} (u : World Public) (program : Program Ops α) (log : List Answer) :
    Option (End α) :=
  let w := world u (schedule log)
  if record w program = log then some (replay w program) else none

end BelaySqlite
