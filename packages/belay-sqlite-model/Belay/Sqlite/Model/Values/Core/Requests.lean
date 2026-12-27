module

public import Belay.Core.Effects.Exec

public section

set_option doc.verso true

/-! SQLite asks for environmental facts and choices among legal productions.
The producer resolves the data and the permitted alternatives before it asks. -/

namespace Belay.Sqlite.Model

open Belay.Core.Effects

/-- SQLite questions indexed by their answer types. For a tied group of three
rows, {lean}`SqliteRequest.permutation 3` concerns three distinct occurrences
even if all payloads agree. -/
inductive SqliteRequest : Type → Type 1 where
  /-- Read Julian milliseconds from the VFS. -/
  | clock : SqliteRequest Int
  /-- Consume exactly the requested number of bytes from the entropy source. -/
  | randomBytes (n : Nat) : SqliteRequest ByteArray
  /-- Order the occurrences of a group for which all orders are permitted. -/
  | permutation (n : Nat) : SqliteRequest (List Nat)
  /-- Select an index into a nonempty collection of legal alternatives. -/
  | select (n : Nat) (positive : 0 < n) : SqliteRequest (Fin n)

namespace SqliteRequest

/-- Only the clock and the entropy source ask for environmental inputs. -/
@[expose] def origin : {α : Type} → SqliteRequest α → Origin
  | _, .clock => .environment
  | _, .randomBytes _ => .environment
  | _, .permutation _ => .engine
  | _, .select .. => .engine

/-- A legal clock reading fits in signed 64 bits, including readings outside
the SQL date range. An entropy answer has the requested length. A delivery
order uses each occurrence index exactly once. Every typed selection is legal. -/
@[expose] def permits : {α : Type} → SqliteRequest α → α → Prop
  | _, .clock, ms => -(2 ^ 63) ≤ ms ∧ ms < 2 ^ 63
  | _, .randomBytes n, bytes => bytes.size = n
  | _, .permutation n, order => order.Perm (List.range n)
  | _, .select .., _ => True

/-- Each kind has a legal answer. This proposition supplies no time or
entropy to an executing program. Proof sketch: use a representable time,
a buffer of the required size, the original order or the first legal index. -/
theorem inhabited {α : Type} (k : SqliteRequest α) : ∃ x, k.permits x := by
  cases k with
  | clock => exact ⟨0, by unfold permits; decide⟩
  | randomBytes n => exact ⟨⟨Array.replicate n 0⟩, by simp [permits, ByteArray.size]⟩
  | permutation n => exact ⟨List.range n, List.Perm.refl _⟩
  | select _ h => exact ⟨⟨0, h⟩, trivial⟩

/-- The semantics shared by all SQLite request interpreters. -/
@[expose] def semantics : RequestSemantics SqliteRequest :=
  { origin, permits, inhabited }

/-- Use the built-in tests for signed bounds, length and permutation.
The index of a selection already carries its bound. -/
instance {α : Type} (k : SqliteRequest α) (x : α) : Decidable (k.permits x) := by
  cases k <;> unfold permits <;> infer_instance

/-- Validate a proposed answer against the current kind. The producer
must separately establish the correspondence of occurrence identities. -/
@[expose] def accepts {α : Type} (k : SqliteRequest α) (x : α) : Bool :=
  decide (k.permits x)

/-- Keep the producer's order or choose its first alternative. Environmental
requests have no default sample, even for zero bytes. -/
@[expose] def sample : {α : Type} → SqliteRequest α → Option α
  | _, .clock => none
  | _, .randomBytes _ => none
  | _, .permutation n => some (List.range n)
  | _, .select _ h => some ⟨0, h⟩

end SqliteRequest
end Belay.Sqlite.Model
