module

public import Belay.Core.Effects.Syntax
public import Belay.Core.Effects.Requests

public section

set_option doc.verso true

/-! Capability instances build typed instructions. A handler decides how to execute them. -/

namespace Belay.Core.Effects

/-- Request an element of a nonempty domain without deciding how to search it. -/
class Choose (M : Type → Type u) where
  /-- Pick a permitted value. -/
  choose {X : Type} : Choice X → M X

/-- Terminate an unsupported branch independently of modeled control flow. -/
class Gap (G : outParam Type) (M : Type → Type u) where
  /-- Stop with a stable reason. -/
  gap {X : Type} : G → M X

variable {S F G X : Type} {Scope : Type → Type → Type 1}

/-- Obtain the saved state or replace it. -/
instance : MonadStateOf S (Program (Basic S F G) Scope) where
  get := .call .read .ret
  set s := .call (.write s) .ret
  modifyGet f := .call .read fun s =>
    let (a,t) := f s
    .call (.write t) fun _ => .ret a

/-- Reify a compact choice. -/
instance : Choose (Program (Basic S F G) Scope) where
  choose domain := .call (.choose domain) .ret

/-- Reify an unsupported branch. -/
instance : Gap G (Program (Basic S F G) Scope) where
  gap g := .call (.gap g) .ret

/-- Exit to a scope that knows how to handle the reason. -/
class Exit (F : outParam Type) (M : Type → Type u) where
  /-- Leave the current computation with a modeled reason. -/
  exit {X : Type} : F → M X

/-- Reify a control transfer. -/
instance : Exit F (Program (Basic S F G) Scope) where
  exit f := .call (.exit f) .ret

/-- An outcome includes the state even on an exit that a scope can catch. -/
abbrev Result (S F G X : Type) := Outcome S G (Except F X)

/-- The base monad determines which alternatives the interpreter visits.
Use Id for a sample. -/
@[expose] def Machine (M : Type → Type) (S F G X : Type) := S → M (Result S F G X)

variable {M : Type → Type} [Monad M]

/-- Sequence returned values with their paired state. Propagate every stop unchanged. -/
@[expose] def Machine.resume {Y : Type} (k : X → Machine M S F G Y) :
    Result S F G X → M (Result S F G Y)
  | .ret (.ok x) s => k x s
  | .ret (.error f) s => pure (.ret (.error f) s)
  | .unsupported g => pure (.unsupported g)
  | .diverged => pure .diverged

/-- A handler can observe the entire state at an exit before the next bind. -/
instance : Monad (Machine M S F G) where
  pure a := fun s => pure (.ret (.ok a) s)
  bind act k := fun s => act s >>= Machine.resume k

/-- Give the meaning of primitive actions for a specified choice policy. -/
@[expose] def Basic.handle (pick : {X : Type} → Choice X → M X) :
    {X : Type} → Basic S F G X → Machine M S F G X
  | _, .read => fun s => pure (.ret (.ok s) s)
  | _, .write t => fun _ => pure (.ret (.ok ()) t)
  | _, .choose c => fun s => (fun x => Outcome.ret (.ok x) s) <$> pick c
  | _, .exit f => fun s => pure (.ret (.error f) s)
  | _, .gap g => fun _ => pure (.unsupported g)

/-- Run one permitted execution using the default witness at each choice. -/
@[expose] def sample (scope : {X Y : Type} → Scope X Y → Machine Id S F G X → Machine Id S F G Y) :
    Handler (Basic S F G) Scope (Machine Id S F G) :=
  ⟨Basic.handle (M := Id) (fun c => c.sample), scope⟩

end Belay.Core.Effects
