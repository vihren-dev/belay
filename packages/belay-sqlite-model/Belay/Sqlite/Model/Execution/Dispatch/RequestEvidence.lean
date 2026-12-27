module

public import Belay.Sqlite.Model.Values.Exec
public import Belay.Core.Effects

public section

set_option doc.verso true

/-! Exact SQLite replay evidence. Keep these records with the interpreter.
The producer supplies the current resolved site and the indexed occurrences
independently of the log. Unknown correspondence rejects exact replay. -/

namespace Belay.Sqlite.Model.SqliteReplay

open Belay.Core.Effects SqliteRequest

/-- The resolved operation and the indexed alternatives at the moment of demand.
Use a structural site description that changes when the operation changes. -/
structure Context (Site Payload : Type) where
  /-- Producer evidence that identifies the operation at the current path. -/
  site : Site
  /-- Stable occurrence identities and their payloads in producer order.
  Two equal payloads must have different identities. -/
  occurrences : List (List Nat × Payload) := []
  deriving DecidableEq

/-- A recorded answer retains its original kind. Check indices before use. -/
inductive Answer where
  /-- Julian milliseconds supplied by the VFS. -/
  | clock (ms : Int)
  /-- Bytes consumed by this request. -/
  | randomBytes (bytes : ByteArray)
  /-- An order of occurrence indices. -/
  | permutation (indices : List Nat)
  /-- The index of one permitted alternative. -/
  | select (index : Nat)
  deriving DecidableEq

/-- The outer tape key identifies the invocation, scope, site and occurrence.
This entry also records what the site and each answer index meant. -/
structure Entry (Site Payload : Type) where
  /-- Evidence from the original production. -/
  context : Context Site Payload
  /-- The answer supplied to the original continuation. -/
  answer : Answer

variable {Site Payload G X : Type}

/-- Obtain the current context from the producer. Return no context if the
correspondence of an edited site or its occurrences cannot be established. -/
abbrev Lookup (Site Payload : Type) :=
  {A : Type} → Request SqliteRequest A → Option (Context Site Payload)

/-- Number of occurrence identities needed for this kind. -/
@[expose] def arity : {A : Type} → SqliteRequest A → Nat
  | _, .clock | _, .randomBytes _ => 0
  | _, .permutation n | _, .select n _ => n

/-- Store the typed answer without its Lean type index. -/
@[expose] def encode : {A : Type} → SqliteRequest A → A → Answer
  | _, .clock, ms => .clock ms
  | _, .randomBytes _, bytes => .randomBytes bytes
  | _, .permutation _, indices => .permutation indices
  | _, .select .., index => .select index.val

/-- Recover the expected answer type. Reject kind mismatches and invalid
finite indices. The domain check follows this conversion. -/
@[expose] def typed : {A : Type} → SqliteRequest A → Answer → Option A
  | _, .clock, .clock ms => some ms
  | _, .randomBytes _, .randomBytes bytes => some bytes
  | _, .permutation _, .permutation indices => some indices
  | _, .select n _, .select i => if h : i < n then some ⟨i, h⟩ else none
  | _, _, _ => none

/-- For every answer type, {name}`SqliteRequest` kind and value of that
type, applying {name}`typed` to the result of {name}`encode` at the same
kind returns that value. This does not require domain membership.
Proof sketch: each constructor fixes its answer type. Finite indices
carry the required bound. -/
theorem typed_encode (k : SqliteRequest X) (x : X) :
    typed k (encode k x) = some x := by
  cases k <;> simp [encode, typed]

/-- Every SQLite kind admits decidable equality on its answers. -/
@[expose] def answerEq : {A : Type} → SqliteRequest A → DecidableEq A
  | _, .clock => inferInstance
  | _, .randomBytes _ => inferInstance
  | _, .permutation _ => inferInstance
  | _, .select .. => inferInstance

/-- For any context and request kind, the length of {name}`Context.occurrences`
equals the kind's {name}`arity` and the list of first components satisfies
{name}`List.Nodup`. Distinct occurrence identities can have equal payloads. -/
@[expose] def Context.aligned (c : Context Site Payload) (k : SqliteRequest X) : Prop :=
  c.occurrences.length = arity k ∧ (c.occurrences.map Prod.fst).Nodup

/-- Length and distinctness are decidable from the occurrence identities. -/
instance (c : Context Site Payload) (k : SqliteRequest X) : Decidable (c.aligned k) := by
  unfold Context.aligned
  infer_instance

variable [DecidableEq Site] [DecidableEq Payload]

/-- Decode only a known, unchanged question with a legal answer. Require the
actual external input as well as a matching entry for environmental questions. -/
@[expose] def decode (e : Inputs semantics G) (current : Lookup Site Payload)
    (q : Request SqliteRequest X) (entry : Entry Site Payload) : Option X :=
  letI := answerEq q.kind
  if current q = some entry.context ∧ entry.context.aligned q.kind then
    match typed q.kind entry.answer with
    | none => none
    | some x =>
      if q.kind.permits x ∧ (q.kind.origin = .engine ∨ (e.read q).map Subtype.val = some x)
      then some x else none
  else none

/-- For all inputs, current lookups, requests, entries and typed values,
{name}`decode` returns the value if and only if all these conditions hold.
The current {name}`Lookup` returns the recorded {name}`Entry.context`
for the request. That context satisfies {name}`Context.aligned` for the
request kind. Applying {name}`typed` to {name}`Entry.answer` at that kind
returns the value. The value satisfies {name}`SqliteRequest.permits`.
Finally, either {name}`SqliteRequest.origin` is {name}`Origin.engine`,
with no restriction on the external input, or {name}`Inputs.read` returns
the same value after removal of its proof.
Proof sketch: split the context guard, typed conversion and answer guard. -/
theorem decode_iff (e : Inputs semantics G) (current : Lookup Site Payload)
    (q : Request SqliteRequest X) (entry : Entry Site Payload) (x : X) :
    decode e current q entry = some x ↔
      (current q = some entry.context ∧ entry.context.aligned q.kind) ∧
      typed q.kind entry.answer = some x ∧
      q.kind.permits x ∧ (q.kind.origin = .engine ∨ (e.read q).map Subtype.val = some x) := by
  unfold decode
  dsimp only
  split
  · rename_i h
    cases hx : typed q.kind entry.answer with
    | none => simp
    | some y =>
      by_cases eq : y = x
      · subst y
        by_cases engine : q.kind.origin = .engine <;> simp [h, engine]
      · simp [eq, apply_ite (· = some x)]
  · rename_i h
    simp [h]

/-- Encode a typed answer against the current context. Refuse an unknown
site or malformed occurrence list. The decoder independently checks legality. -/
@[expose] def record (current : Lookup Site Payload) (q : Request SqliteRequest X) (x : X) :
    Option (RequestId × Entry Site Payload) := do
  let c ← current q
  if c.aligned q.kind then return (q.id, ⟨c, encode q.kind x⟩) else none

/-- For all inputs, current lookups, requests, typed values, identities and
entries, assume the value satisfies {name}`SqliteRequest.permits` for the
request kind. Assume that either {name}`SqliteRequest.origin` is
{name}`Origin.engine`, with no restriction on the external input, or
{name}`Inputs.read` returns the same value after removal of its proof.
If {name}`record` returns the specified identity and entry, the identity
equals {name}`Request.id` of the request and {name}`decode` of the entry
with the same inputs, lookup and request returns the value.
The theorem requires nothing if either assumption fails or {name}`record`
returns no entry or a different pair.
Proof sketch: successful recording gives alignment. Apply {name}`decode_iff`
and {name}`typed_encode`. -/
theorem record_decodes (e : Inputs semantics G) (current : Lookup Site Payload)
    (q : Request SqliteRequest X) (x : X) (id : RequestId) (entry : Entry Site Payload)
    (legal : q.kind.permits x)
    (agrees : q.kind.origin = .engine ∨ (e.read q).map Subtype.val = some x)
    (saved : record current q x = some (id, entry)) :
    id = q.id ∧ decode e current q entry = some x := by
  cases h : current q with
  | none => simp [record, h] at saved
  | some c =>
    by_cases valid : c.aligned q.kind
    · simp [record, h, valid] at saved
      obtain ⟨rfl, rfl⟩ := saved
      exact ⟨rfl, (decode_iff ..).mpr ⟨⟨h, valid⟩, typed_encode .., legal, agrees⟩⟩
    · simp [record, h, valid] at saved

/-- Supply the checked decoder to exact replay. Its handler also checks
the dynamic identity and the final unread suffix. -/
@[expose] def decoder (e : Inputs semantics G) (current : Lookup Site Payload) :
    Decoder e (Entry Site Payload) where
  decode := decode e current
  valid q entry x h := ((decode_iff e current q entry x).mp h).2.2.1
  agrees q entry x h external :=
    ((decode_iff e current q entry x).mp h).2.2.2.resolve_left external

end Belay.Sqlite.Model.SqliteReplay
