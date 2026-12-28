import BelayFoundations.Core

set_option doc.verso true

/-! Name internal decisions and external inputs separately. Validate a recorded
answer against the expected identity before adding it to the evidence. -/

namespace BelayFoundations

/-- An internal decision, such as the third approval in a session. Share the
saved program to reuse a decision. A new reservation gets a distinct index. -/
structure Key where
  private mk ::
  /-- Caller-assigned session namespace. Use zero for an isolated run. -/
  root : Nat
  /-- Reservation ordinal, starting at zero even if forcing happens later. -/
  index : Nat
  /-- Request family, such as approval. Use zero for a single family. -/
  kind : Nat
  /-- Answer domain identifier, such as a deck size. Use zero for a fixed domain. -/
  domain : Nat
  deriving DecidableEq, Repr

/-- An external occurrence, such as the closing clock read in the second event.
The slot belongs to the logical input even when earlier reads are optional. -/
structure InputId where
  private mk ::
  /-- Session namespace, shared with the internal decisions for this run. -/
  root : Nat
  /-- Logical event number, counting lost replies too. -/
  event : Nat
  /-- Input family, such as a clock. Use zero for a single family. -/
  kind : Nat
  /-- Stable occurrence within the event. Use zero for a single occurrence. -/
  slot : Nat
  /-- Answer domain identifier. Use zero for a fixed domain. -/
  domain : Nat
  deriving DecidableEq, Repr

namespace LowLevel

/-- Explicit internal identity for interpreters and proofs. For example, index
zero denotes the first reservation. Repeating the arguments shares a decision. -/
def key (root index kind domain : Nat) : Key := ⟨root, index, kind, domain⟩

/-- Explicit external identity for replay and intentional sharing. A second
read of the same closing clock uses the same slot and event. -/
def input (root event kind slot domain : Nat) : InputId := ⟨root, event, kind, slot, domain⟩

end LowLevel

open Exec

/-- Embed named choices into an application interface. For a Boolean world
indexed directly by {name}`Key`, use the identity function. -/
structure Embedding (K : Type) (I : Interface) where
  /-- Assign a question and thereby its dependent answer type. -/
  question : K → I.Q
  /-- For every pair of names, equal questions require equal names. -/
  faithful : ∀ a b, question a = question b → a = b

namespace Embedding
variable {K : Type} {I : Interface}

/-- Ask directly when no evidence needs importing. For example, defer a
shuffle with its reserved {name}`Key`. -/
def request (e : Embedding K I) (k : K) : Program I (I.A (e.question k)) :=
  Program.query (e.question k)

/-- Import a typed answer only on an exact identity match. For example, an
approval from another session fails even when both answers are Boolean.
Use structural equality on {name}`InputId` to check all five components. -/
def validate [DecidableEq K] (e : Embedding K I) (expected received : K)
    (answer : I.A (e.question received)) : Option ((q : I.Q) × I.A q) :=
  if expected = received then some ⟨e.question received, answer⟩ else none

/-- For every embedding and typed answer, validation succeeds exactly when
the received and expected identities agree. Split on identity equality. -/
theorem valid_iff [DecidableEq K] (e : Embedding K I) (expected received : K)
    (answer : I.A (e.question received)) :
    (e.validate expected received answer).isSome = true ↔ expected = received := by
  unfold validate
  split <;> simp_all

end Embedding
end BelayFoundations
