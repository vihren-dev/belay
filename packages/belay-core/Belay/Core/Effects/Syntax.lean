module

public import Belay.Core.Nondeterminism.Exec

public section

set_option doc.verso true

/-! Scoped internal programs. An invocation controls only the nested body.
It returns to a separate continuation outside the scope. -/

namespace Belay.Core.Effects

/-- A program parameterized by ordinary operations and scopes. Each scope
can change the result type of its body. -/
inductive Program (Op : Type → Type 1) (Scope : Type → Type → Type 1) : Type → Type 1 where
  /-- Finish with a value. -/
  | ret {A} (value : A) : Program Op Scope A
  /-- The continuation can inspect the concrete result of one operation. -/
  | call {A X} (op : Op X) (next : X → Program Op Scope A) : Program Op Scope A
  /-- The handler receives one nested body and returns a value to the outer program. -/
  | scoped {A X Y} (tag : Scope X Y) (body : Program Op Scope X)
      (next : Y → Program Op Scope A) : Program Op Scope A

variable {Op : Type → Type 1} {Scope : Type → Type → Type 1} {A B : Type}

/-- Append work outside every scope in the first program. -/
@[expose] def Program.bind (p : Program Op Scope A) (f : A → Program Op Scope B) :
    Program Op Scope B :=
  match p with
  | .ret a => f a
  | .call op next => .call op fun x => (next x).bind f
  | .scoped tag body next => .scoped tag body fun y => (next y).bind f

/-- Author programs in do notation without selecting an interpreter. -/
instance : Monad (Program Op Scope) where
  pure := .ret
  bind := Program.bind

/-- An operation interpreter and its policy for nested computations. -/
structure Handler (Op : Type → Type 1) (Scope : Type → Type → Type 1) (M : Type → Type u) where
  /-- Interpret one operation. -/
  call : {X : Type} → Op X → M X
  /-- Interpret the body inside the requested scope. -/
  scope : {X Y : Type} → Scope X Y → M X → M Y

/-- Interpret the syntax with the supplied handlers. Interpret a scope's
continuation only after its handler returns. -/
@[expose] def Program.fold {M : Type → Type u} [Monad M] (h : Handler Op Scope M) :
    {A : Type} → Program Op Scope A → M A
  | _, .ret a => pure a
  | _, .call op next => h.call op >>= fun x => (next x).fold h
  | _, .scoped tag body next => h.scope tag (body.fold h) >>= fun y => (next y).fold h

/-- Combine disjoint operation vocabularies at the consumer of both. -/
inductive Union (L R : Type → Type 1) (X : Type) where
  /-- An operation of the first vocabulary. -/
  | left (op : L X)
  /-- An operation of the second vocabulary. -/
  | right (op : R X)

/-- A choice exposes an independent domain and one inexpensive, valid sample. -/
structure Choice (X : Type) where
  /-- All permitted answers. -/
  permits : ND X
  /-- The default answer requires no enumeration. -/
  sample : X
  /-- The default belongs to the domain. -/
  valid : permits sample

/-- Small operations shared across engines. Exits can be handled by a scope.
A gap always ends the branch. -/
inductive Basic (S F G : Type) : Type → Type 1 where
  /-- Inspect the current state. -/
  | read : Basic S F G S
  /-- Replace the current state. -/
  | write (s : S) : Basic S F G Unit
  /-- Select a permitted value. -/
  | choose {X} (choice : Choice X) : Basic S F G X
  /-- Transfer control to an enclosing handler with a reason. -/
  | exit {X} (reason : F) : Basic S F G X
  /-- Stop an unmodeled branch. -/
  | gap {X} (reason : G) : Basic S F G X

end Belay.Core.Effects
