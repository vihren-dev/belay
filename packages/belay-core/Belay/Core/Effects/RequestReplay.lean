module

public import Belay.Core.Effects.RequestInterpreters

public section

set_option doc.verso true

/-! Exact replay of a demand-ordered log. Its cursor is separate from the
database state. A replay failure cannot be caught as a modeled exit. -/

namespace Belay.Core.Effects

variable {K : Type → Type 1} {S F G X Y E : Type} {Scope : Type → Type → Type 1}
  {m : RequestSemantics K}

/-- Reject missing or unused entries, a changed identity, or an incompatible answer. -/
inductive ReplayFailure where
  /-- No evidence remains for the current demand. -/
  | missing (id : RequestId)
  /-- Unconsumed evidence remains at the end of the run. -/
  | unexpected (id : RequestId)
  /-- The next evidence belongs to a different demand. -/
  | mismatch (expected actual : RequestId)
  /-- The decoder rejected the recorded answer or its correspondence. -/
  | invalid (id : RequestId)
  deriving DecidableEq, Repr

/-- Engine-specific evidence includes enough information to check the kind,
domain and occurrence correspondence. The outer key fixes the dynamic path. -/
abbrev Tape (E : Type) := List (RequestId × E)

/-- Replay errors and the unread suffix are independent of modeled control flow. -/
abbrev Replay (E : Type) := StateT (Tape E) (Except ReplayFailure)

/-- For each request, decode an entry against the current question and inputs. -/
structure Decoder (e : Inputs m G) (E : Type) where
  /-- The consumer checks the kind, answer type and producer-specific alignment. -/
  decode : {A : Type} → Request K A → E → Option A
  /-- Every accepted value satisfies the current domain. -/
  valid : ∀ {A} (q : Request K A) (d : E) (x : A), decode q d = some x → m.permits q.kind x
  /-- Every accepted external answer agrees with the fixed input for this question. -/
  agrees : ∀ {A} (q : Request K A) (d : E) (x : A), decode q d = some x →
    m.origin q.kind ≠ .engine → (e.read q).map Subtype.val = some x

namespace Decoder

variable {e : Inputs m G}

/-- Consume exactly one checked answer. On failure report the affected identity. -/
@[expose] def replay (d : Decoder e E) (q : Request K X) : Machine (Replay E) S F G X :=
  fun s log => match log with
    | [] => .error (.missing q.id)
    | (id, value) :: tail =>
      if id = q.id then
        match d.decode q value with
        | some x => .ok (.ret (.ok x) s, tail)
        | none => .error (.invalid q.id)
      else .error (.mismatch q.id id)

/-- Replay identified requests. Anonymous basic choices use their default sample. -/
@[expose] def handler (d : Decoder e E) (scope : Scopes Scope (Machine (Replay E) S F G)) :
    Handler (Operations K S F G) Scope (Machine (Replay E) S F G) where
  call
    | .left q => d.replay q
    | .right op => Basic.handle (M := Replay E) (fun c => pure c.sample) op
  scope := scope

/-- Reject any remaining evidence, even after an abnormal exit. -/
@[expose] def finish (run : Machine (Replay E) S F G X) (s : S) (log : Tape E) :
    Except ReplayFailure (Result S F G X) := do
  let (result, tail) ← run s log
  match tail with
  | [] => return result
  | (id, _) :: _ => throw (.unexpected id)

/-- For every state and tape, every successful replay result belongs to
the reference relation. A replay failure makes no claim about SQL behavior. -/
@[expose] def Valid (run : Machine (Replay E) S F G X) (spec : Machine ND S F G X) : Prop :=
  ∀ s log result tail, run s log = .ok (result, tail) → spec s result

/-- Validity for an action and each possible continuation implies validity
for their bind. Proof sketch: split at the unread suffix after the first
action. Only a normal return runs the continuation. -/
theorem Valid.bind {a : Machine (Replay E) S F G X} {b : Machine ND S F G X}
    {f : X → Machine (Replay E) S F G Y} {g : X → Machine ND S F G Y}
    (h : Valid a b) (next : ∀ x, Valid (f x) (g x)) : Valid (a >>= f) (b >>= g) := by
  intro s log result tail ok
  change (a s >>= Machine.resume f) log = _ at ok
  change (a s log >>= fun pair => Machine.resume f pair.1 pair.2) = _ at ok
  cases h₁ : a s log with
  | error err => rw [h₁] at ok; contradiction
  | ok pair =>
    obtain ⟨mid, rest⟩ := pair
    rw [h₁] at ok
    refine ND.bind_of_apply (h s log mid rest h₁) ?_
    cases mid with
    | ret a t =>
      cases a with
      | ok x => exact next x t rest result tail ok
      | error => cases ok; rfl
    | unsupported | diverged => cases ok; rfl

/-- Replaying one request gives only reference outcomes.
Proof sketch: every success has a matching entry. Use its domain proof for
an engine choice and its agreement with the fixed input otherwise. -/
theorem valid_replay (d : Decoder e E) (q : Request K X) :
    Valid (S := S) (F := F) (d.replay q) (e.interpret (fun r => m.permits r.kind) q) := by
  intro s log result tail ok
  unfold replay at ok
  split at ok
  · contradiction
  · rename_i id value rest
    split at ok
    · split at ok
      · rename_i x hx
        cases ok
        unfold Inputs.interpret
        split
        · exact ⟨x, d.valid q value x hx, rfl⟩
        · have eq := d.agrees q value x hx ‹_›
          cases h : e.read q with
          | none => simp [h] at eq
          | some y =>
            simp [h] at eq
            subst x
            unfold Inputs.external
            rw [h]
            rfl
      · contradiction
    · contradiction

/-- Basic actions replay their default choices and leave the log unchanged.
Proof sketch: use the default membership law after evaluating each action. -/
theorem valid_basic (op : Basic S F G X) :
    Valid (Basic.handle (M := Replay E) (fun c => pure c.sample) op)
      (Basic.handle (M := ND) (fun c => c.permits) op) := by
  intro s log result tail h
  cases op <;> cases h <;> exact basic_allows _ s

/-- Every successful complete replay is a reference outcome if the scope
handlers preserve validity. Proof sketch: simulate the entire program, then
remove the final check for unused entries from the successful run. -/
theorem finish_valid (d : Decoder e E) (run : Scopes Scope (Machine (Replay E) S F G))
    (spec : Scopes Scope (Machine ND S F G))
    (law : ∀ {A B} (tag : Scope A B) {a b}, Valid a b → Valid (run tag a) (spec tag b))
    (p : Program (Operations K S F G) Scope X) (s : S) (log : Tape E) (out : Result S F G X)
    (ok : finish (p.fold (d.handler run)) s log = .ok out) :
    p.fold (e.relational spec) s out := by
  have h : Valid (p.fold (d.handler run)) (p.fold (e.relational spec)) := by
    refine Simulation.fold (l := d.handler run) (r := e.relational spec)
      (rel := fun a b => Valid a b)
      { ret := ?_, call := ?_, scope := law, bind := Valid.bind } p
    · intro A x state tape result tail eq
      cases eq
      rfl
    · intro A op
      cases op with
      | left q => exact d.valid_replay q
      | right op => exact valid_basic op
  unfold finish at ok
  cases eq : p.fold (d.handler run) s log with
  | error => rw [eq] at ok; contradiction
  | ok pair =>
    obtain ⟨result, tail⟩ := pair
    rw [eq] at ok
    cases tail with
    | cons => contradiction
    | nil => cases ok; exact h s log _ [] eq

end Decoder
end Belay.Core.Effects
