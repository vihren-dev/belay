module

public import Belay.Sqlite.Model.Bags.Assignment

public section

set_option doc.verso true

/-! Observe a physical key before conditioning on a recorded answer.
All payloads at the key matter for uniqueness. Only matching payloads
matter for subsequent requests. -/

namespace Belay.Sqlite.Model.Bags.Assignment

variable {α : Type}

/-- List the pinned keys followed by the free slots of {lit}`s`.
All layouts of the group have this domain. -/
@[expose] def keys (s : Assignment α) : List Nat :=
  s.pins.map Prod.fst ++ s.slots

/-- Possible answers to a point read, with multiplicity immaterial.
This takes linear time even if every occurrence can fill the slot. -/
@[expose] def answers (s : Assignment α) (k : Nat) : List (Option α) :=
  if k ∈ s.keys then
    let fixed := (s.pins.filter fun p => p.1 == k).map Prod.snd
    (if k ∈ s.slots then s.pool ++ fixed else fixed).map some
  else [none]

/-- Retain layouts whose full row or absence passes the observation.
Projecting the row inside the predicate keeps hidden columns correlated. -/
@[expose] def observe [DecidableEq α] (s : Assignment α) (k : Nat)
    (accept : Option α → Bool) : List (Assignment α) :=
  if k ∈ s.keys then s.probe k (fun a => accept (some a))
  else if accept none then [s] else []

end Belay.Sqlite.Model.Bags.Assignment
