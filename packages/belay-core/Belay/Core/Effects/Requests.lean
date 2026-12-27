module

public section

set_option doc.verso true

/-! Typed questions and deterministic allocation. Pass the returned allocator
to the next demand in that branch. Keep it outside the state restored by a
rollback. Sibling alternatives start with independent copies of the input. -/

namespace Belay.Core.Effects

/-- Identity of one dynamic question. Use the allocator to create a fresh
identity. A replay record can carry an existing path. -/
structure RequestId where
  /-- Innermost segment first, so that nested scopes share their suffix. -/
  path : List Nat
  deriving DecidableEq, BEq, Hashable, Repr

/-- Distinguish external inputs from alternatives within one fixed environment. -/
inductive Origin where
  /-- An input, such as a clock reading. -/
  | environment
  /-- A choice, such as the order of tied rows. -/
  | engine
  deriving DecidableEq, Repr

/-- One operation for a typed effect program. Its kind fixes the answer type. -/
structure Request (Kind : Type → Type 1) (α : Type) where
  /-- Reuse an identity only for the same question and answer. -/
  id : RequestId
  /-- The question, including the data that determines its domain. -/
  kind : Kind α

/-- Define the meaning of each kind independently of any search procedure. -/
structure RequestSemantics (Kind : Type → Type 1) where
  /-- The kind determines who supplies the answer. -/
  origin : {α : Type} → Kind α → Origin
  /-- For a kind and a value, the value is legal for that kind. -/
  permits : {α : Type} → Kind α → α → Prop
  /-- For every answer type and kind, at least one answer is legal. -/
  inhabited : ∀ {α : Type} (k : Kind α), ∃ x, permits k x

/-- Sparse natural-number keys for caller-supplied roots and site counters.
Remove the low bit of each positive key on descent. A large supplied
identity uses space proportional to its bit length, independent of gaps
between identities. Core depends only on the Lean prelude. -/
private inductive RequestMap (α : Type) where
  /-- No keys below this prefix. -/
  | empty
  /-- Key zero and the subtrees for positive odd and positive even keys. -/
  | node (value : Option α) (odd even : RequestMap α)

namespace RequestMap

/-- View the node as three parts. An absent branch has no entries. -/
private def parts : RequestMap α → Option α × RequestMap α × RequestMap α
  | .empty => (none, .empty, .empty)
  | .node v a b => (v, a, b)

/-- Find a key by its low bits, using the default only for an absent key. -/
private def get (m : RequestMap α) (k : Nat) (fallback : α) : α :=
  let (v, a, b) := parts m
  match k with
  | 0 => v.getD fallback
  | n + 1 => get (if n % 2 == 0 then a else b) (n / 2) fallback
termination_by k

/-- Replace a single entry while sharing all unaffected branches. -/
private def put (m : RequestMap α) (k : Nat) (x : α) : RequestMap α :=
  let (v, a, b) := parts m
  match k with
  | 0 => .node (some x) a b
  | n + 1 =>
    if n % 2 == 0 then .node v (put a (n / 2) x) b
    else .node v a (put b (n / 2) x)
termination_by k

end RequestMap

/-- Local allocation state for one invocation or nested computation. -/
structure RequestScope where
  private mk ::
  /-- Each child prepends a tag, a site and an occurrence to its parent's path. -/
  path : List Nat
  /-- The next occurrence at each tag and site. Tag zero is for direct requests. -/
  private counters : RequestMap (RequestMap Nat) := .empty

/-- Invocation allocator for one interaction. Start with {lit}`RequestRoots.empty`. -/
structure RequestRoots where
  private mk ::
  /-- The next sequential invocation number. -/
  private next : Nat := 0
  /-- Logical roots already in use, including those from rolled-back executions. -/
  private used : RequestMap Bool := .empty

namespace RequestRoots

/-- An interaction with no invocations. -/
def empty : RequestRoots := {}

/-- Start an invocation when no caller identity is available. -/
def automatic (r : RequestRoots) : RequestScope × RequestRoots :=
  ({ path := [0, r.next] }, { r with next := r.next + 1 })

/-- Reserve a caller identity, for example a recording operation number.
Reject a second use in the same interaction. -/
def supplied (r : RequestRoots) (id : Nat) : Option (RequestScope × RequestRoots) :=
  if r.used.get id false then none
  else some ({ path := [1, id] }, { r with used := r.used.put id true })

end RequestRoots
namespace RequestScope

/-- Read the next occurrence at a tag and site without consuming it. -/
def occurrence (s : RequestScope) (tag site : Nat) : Nat :=
  (s.counters.get tag .empty).get site 0

/-- Allocate one segment on demand. Only the matching counter advances. -/
def allocate (s : RequestScope) (tag site : Nat) : List Nat × RequestScope :=
  let n := s.occurrence tag site
  (tag :: site :: n :: s.path, { s with counters := s.counters.put tag ((s.counters.get tag .empty).put site (n + 1)) })

/-- Ask a fresh question at a static site, for example a resolved expression. -/
def fresh {Kind : Type → Type 1} {α : Type} (s : RequestScope)
    (site : Nat) (k : Kind α) : Request Kind α × RequestScope :=
  let (path, next) := s.allocate 0 site
  (⟨⟨path⟩, k⟩, next)

/-- Allocate a nested computation of the given kind at a static site.
Use the first scope inside the body. Resume the parent with the second scope. -/
def child (s : RequestScope) (kind site : Nat) : RequestScope × RequestScope :=
  let (path, next) := s.allocate (kind + 1) site
  ({ path }, next)

end RequestScope
end Belay.Core.Effects
