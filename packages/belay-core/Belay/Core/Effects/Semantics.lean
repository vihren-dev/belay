module

public import Belay.Core.Effects.Laws
public import Belay.Core.Nondeterminism
import all Belay.Core.Effects.Exec

public section

set_option doc.verso true

/-! The default execution witnesses membership in the mathematical interpretation.
Scope handlers supply their own law for each engine. -/

namespace Belay.Core.Effects

variable {S F G X Y : Type} {Scope : Type → Type → Type 1}

/-- Interpret a choice by its entire domain. -/
@[expose] def meaning (scope : {X Y : Type} → Scope X Y → Machine ND S F G X → Machine ND S F G Y) :
    Handler (Basic S F G) Scope (Machine ND S F G) :=
  ⟨Basic.handle (M := ND) (fun c => c.permits), scope⟩

/-- Given a deterministic and a relational {name}`Machine`, at every initial state
the relation contains the entire outcome returned by the deterministic machine. -/
@[expose] def Allows (run : Machine Id S F G X) (spec : Machine ND S F G X) : Prop :=
  ∀ s, spec s (run s)

/-- For any machines satisfying {name}`Allows` and continuations satisfying it
for every returned value, their binds satisfy it too. Both machines propagate
exits, gaps and divergence without invoking the continuations.
Proof sketch: use the sampled intermediate outcome as the witness.
Only a normal return needs the continuation hypothesis. -/
theorem Allows.bind {a : Machine Id S F G X} {b : Machine ND S F G X}
    {f : X → Machine Id S F G Y} {g : X → Machine ND S F G Y}
    (h : Allows a b) (next : ∀ x, Allows (f x) (g x)) : Allows (a >>= f) (b >>= g) := by
  intro s
  change (b s >>= Machine.resume g) (Machine.resume f (a s))
  refine ND.bind_of_apply (h s) ?_
  cases a s with
  | ret result t =>
    cases result with
    | ok x => exact next x t
    | error => exact rfl
  | unsupported | diverged => exact rfl

/-- For every {name}`Basic` operation, {name}`Basic.handle` with the sample
satisfies {name}`Allows` against the handler with all permitted choices.
Proof sketch: use the domain witness on a choice and singleton membership otherwise. -/
theorem basic_allows (op : Basic S F G X) :
    Allows (Basic.handle (M := Id) (fun c => c.sample) op)
      (Basic.handle (M := ND) (fun c => c.permits) op) := by
  intro s
  cases op with
  | choose c => exact ⟨_, c.valid, rfl⟩
  | read | write | exit | gap => exact rfl

/-- For any deterministic and relational scope handlers preserving {name}`Allows`
for every tag and related pair of bodies, folding any basic program with
{name}`sample` satisfies {name}`Allows` against its fold with {name}`meaning`.
Proof sketch: combine the primitive and sequencing laws by structural simulation. -/
theorem sample_allowed
    (run : {X Y : Type} → Scope X Y → Machine Id S F G X → Machine Id S F G Y)
    (spec : {X Y : Type} → Scope X Y → Machine ND S F G X → Machine ND S F G Y)
    (law : ∀ {X Y : Type} (tag : Scope X Y) {a b}, Allows a b → Allows (run tag a) (spec tag b))
    (p : Program (Basic S F G) Scope X) :
    Allows (p.fold (sample run)) (p.fold (meaning spec)) :=
  Simulation.fold (l := sample run) (r := meaning spec) (rel := fun a b => Allows a b)
    { ret := fun _ _ => rfl
      call := basic_allows
      scope := law
      bind := Allows.bind } p

/-- Given a companion deterministic scope handler and a relational handler
preserving {name}`Allows` for every tag and related pair of bodies, every basic
program folded with {name}`meaning` admits some outcome at each starting state.
Proof sketch: the default execution supplies the witness. -/
theorem meaning_total
    (run : {X Y : Type} → Scope X Y → Machine Id S F G X → Machine Id S F G Y)
    (spec : {X Y : Type} → Scope X Y → Machine ND S F G X → Machine ND S F G Y)
    (law : ∀ {X Y : Type} (tag : Scope X Y) {a b}, Allows a b → Allows (run tag a) (spec tag b))
    (p : Program (Basic S F G) Scope X) (s : S) :
    ∃ r, p.fold (meaning spec) s r :=
  ⟨_, sample_allowed run spec law p s⟩

end Belay.Core.Effects
