module

public section

set_option doc.verso true

/-! A group of tied rows can occupy a consecutive interval of new rowids.
Keep one occurrence for every row, even when some payloads agree. -/

namespace Belay.Sqlite.Model.Bags

/-- A partial bijection between slots and row occurrences in one group. -/
structure Assignment (α : Type) where
  /-- Slots whose contents remain unknown. -/
  slots : List Nat
  /-- Unassigned occurrences, with multiplicity. -/
  pool : List α
  /-- Slot contents fixed by earlier observations. -/
  pins : List (Nat × α)

namespace Assignment

variable {α : Type}

/-- Start an unconstrained group at the producer's next rowid. -/
@[expose] def fresh (start : Nat) (rows : List α) : Assignment α :=
  ⟨List.range' start rows.length, rows, []⟩

/-- Obtain one witness without searching for other assignments. -/
@[expose] def sample (s : Assignment α) : List (Nat × α) :=
  s.pins ++ s.slots.zip s.pool

/-- Restrict to assignments containing this pair. Repeated evidence is
idempotent. A new pin consumes exactly one copy of the value. -/
@[expose] def pin [DecidableEq α] (s : Assignment α) (k : Nat) (a : α) :
    Option (Assignment α) :=
  if (k, a) ∈ s.pins then some s
  else if k ∈ s.slots ∧ a ∈ s.pool then
    some ⟨s.slots.erase k, s.pool.erase a, (k, a) :: s.pins⟩
  else none

/-- Enumerate distinct payloads compatible with a partial read. Each
successful alternative remembers the entire payload at the observed slot. -/
@[expose] def probe [DecidableEq α] (s : Assignment α) (k : Nat) (accept : α → Bool) :
    List (Assignment α) :=
  let fixed := (s.pins.filter fun p => p.1 == k).map Prod.snd
  let choices := if k ∈ s.slots then s.pool ++ fixed else fixed
  (choices.filter accept).eraseDups.filterMap (s.pin k)

/-- If the row at this slot has the expected payload, replace it or
delete it. A transaction can keep the intermediate {name}`pin` result
for rollback, since the read also constrains the earlier image. -/
@[expose] def edit [DecidableEq α] (s : Assignment α) (k : Nat) (old : α)
    (value : Option α) : Option (Assignment α) := do
  let t ← s.pin k old
  let others := t.pins.erase (k, old)
  return { t with pins := (value.map (k, ·)).toList ++ others }

end Assignment
end Belay.Sqlite.Model.Bags
