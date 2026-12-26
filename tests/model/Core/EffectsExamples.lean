import Belay.Core

set_option doc.verso true

/-! Exercise Belay.Core.Effects to check shared choices, caught and escaping exits,
gaps, sample soundness and interleaving operations from distinct vocabularies. -/

namespace EffectsExamples

open Belay Belay.Core.Effects

/-- A frame reports an exit to the caller as false. -/
inductive Frame : Type → Type → Type 1 where
  /-- Run the body as a statement. -/
  | statement : Frame Unit Bool

/-- State is a counter. The exit and gap reasons are distinct. -/
abbrev P := Program (Basic Nat Unit String) Frame

/-- A frame restores only the failed body's changes. -/
def finish (saved : Nat) : Result Nat Unit String Unit → Result Nat Unit String Bool
  | .ret (.ok _) s => .ret (.ok true) s
  | .ret (.error _) _ => .ret (.ok false) saved
  | .unsupported g => .unsupported g
  | .diverged => .diverged

/-- Apply the same frame policy to each interpreted outcome. -/
def frame {M : Type → Type} [Monad M] : {X Y : Type} → Frame X Y →
    Machine M Nat Unit String X → Machine M Nat Unit String Y
  | _, _, .statement, body => fun s => finish s <$> body s

/-- Every permitted body outcome gives a permitted framed outcome. -/
theorem frame_law {X Y : Type} (tag : Frame X Y) {a b} (h : Allows a b) :
    Allows (frame (M := Id) tag a) (frame (M := ND) tag b) := by
  cases tag
  exact fun s => ⟨_, h s, rfl⟩

/-- Sample the program from zero. -/
def run {X} (p : P X) : Result Nat Unit String X :=
  p.fold (sample (frame (M := Id))) 0

/-- All outcomes of the same program from zero. -/
def possible {X} (p : P X) : ND (Result Nat Unit String X) :=
  p.fold (meaning (frame (M := ND))) 0

/-- Every program in this vocabulary has a valid sample. -/
theorem sound {X} (p : P X) : possible p (run p) :=
  sample_allowed (frame (M := Id)) (frame (M := ND)) frame_law p 0

/-- A caller can use the same choice twice without assigning it an identity. -/
def pair [Monad M] [Choose M] : M (Bool × Bool) := do
  let b ← Choose.choose ⟨fun _ => True, false, trivial⟩
  return (b, b)

/-- Exactly the pairs of equal bits are possible. -/
example (r : Result Nat Unit String (Bool × Bool)) :
    possible pair r ↔ ∃ b, r = .ret (.ok (b,b)) 0 := by
  constructor
  · rintro ⟨_, ⟨b, _, rfl⟩, h⟩
    exact ⟨b, h⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, ⟨b, trivial, rfl⟩, rfl⟩

/-- An uncaught exit keeps the state for its enclosing handler. -/
def failed : P Unit := do
  set 9
  Exit.exit ()

/-- The inner frame restores the outer value. After the outer frame, increment it. -/
def nested : P Nat := do
  let _ ← Program.scoped .statement (do
    set 3
    let _ ← Program.scoped .statement failed .ret
    pure ()) .ret
  let saved ← get
  set (saved + 1)
  pure saved

example : run failed = .ret (.error ()) 9 := rfl
example : run nested = .ret (.ok 3) 4 := rfl

/-- Both a gap and a success can occur at one choice point. -/
def mixed : P Unit := do
  let b ← Choose.choose ⟨fun _ => True, false, trivial⟩
  if b then Gap.gap "missing" else pure ()

example : possible mixed (.ret (.ok ()) 0) := sound mixed
example : possible mixed (.unsupported "missing") := by
  exact ⟨_, ⟨true, trivial, rfl⟩, _, rfl, rfl⟩

/-- A producer can ask for more input without knowing the consumer's vocabulary. -/
class Source (M : Type → Type u) where
  /-- Read the next row or signal a production fault. -/
  row : M Nat

/-- A consumer can store the row and tell the producer whether to continue. -/
class Sink (M : Type → Type u) where
  /-- Save a row and return the demand for the next row. -/
  save : Nat → M Bool

/-- Stream two rows, respecting the consumer's demand for the second one. -/
def stream [Monad M] [Source M] (consume : Nat → M Bool) : M Unit := do
  let more ← consume (← Source.row)
  if more then
    let _ ← consume (← Source.row)
    pure ()

/-- Buffer both rows before the first consumer effect. -/
def buffer [Monad M] [Source M] (consume : Nat → M Bool) : M Unit := do
  let x ← Source.row
  let y ← Source.row
  if ← consume x then
    let _ ← consume y
    pure ()

/-- The query vocabulary. -/
inductive ReadOp : Type → Type 1 where
  /-- Request one row. -/
  | row : ReadOp Nat

/-- The mutation vocabulary. -/
inductive WriteOp : Type → Type 1 where
  /-- Save one row. -/
  | save (n : Nat) : WriteOp Bool

/-- The caller combines both sets of instructions. -/
abbrev Copy := Program (Belay.Core.Effects.Union ReadOp WriteOp) Frame

/-- Inject source operations on the left. -/
instance : Source Copy where
  row := .call (.left .row) .ret

/-- Inject consumer operations on the right. -/
instance : Sink Copy where
  save n := .call (.right (.save n)) .ret

/-- Read one row, fault on the next read, and stop after the first write. -/
def copyHandler : Handler (Belay.Core.Effects.Union ReadOp WriteOp) Frame (Machine Id Nat Unit String) where
  call := fun {X} op => match X, op with
    | _, .left .row => fun s => if s = 0 then .ret (.ok 42) 1 else .ret (.error ()) s
    | _, .right (.save n) => fun _ => .ret (.ok false) n
  scope := frame

example : (stream (M := Copy) Sink.save).fold copyHandler 0 = .ret (.ok ()) 42 := rfl
example : (buffer (M := Copy) Sink.save).fold copyHandler 0 = .ret (.error ()) 1 := rfl

end EffectsExamples
