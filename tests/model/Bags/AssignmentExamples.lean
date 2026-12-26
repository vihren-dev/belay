import Belay.Sqlite.Model

set_option doc.verso true

/-! Compare delayed rowid assignments with concrete tables after each point read. -/

open Belay.Sqlite.Model.Bags

namespace AssignmentExamples

/-- Every completion of a small residual group. A rowid identifies a row
independently of its position in the list of pairs. -/
private def completions (s : Assignment Nat) : List (List (Nat × Nat)) :=
  (permutationsOf s.pool).map fun rows => s.pins ++ s.slots.zip rows

/-- Compare {name}`Assignment.answers` with the concrete replies before
conditioning, then {name}`Assignment.observe` with the filtered layouts.
An unknown slot outside the group must return a single absent reply. -/
private def point (s : Assignment Nat) (tables : List (List (Nat × Nat))) (k : Nat) : Bool :=
  let read := fun (t : List (Nat × Nat)) => (t.find? (fun p => p.1 == k)).map Prod.snd
  let expected := (tables.map read).eraseDups
  (s.answers k).eraseDups.isPerm expected &&
  (none :: expected).all fun o =>
    let kept := (s.observe k (· == o)).flatMap completions
    let matching := tables.filter (fun t => read t == o)
    kept.all (fun a => matching.any (a.isPerm ·)) && matching.all (fun a => kept.any (a.isPerm ·))

/-- Check both inclusions for {name}`Assignment.pin` and check that
{name}`Assignment.sample` gives a surviving table. At each read the
reference calculation filters concrete tables by the observed pair.
Compare {name}`Assignment.answers` and {name}`Assignment.observe` at each
key in the probes, including after the last pin. -/
private def agrees (probes : List (Nat × Nat)) (depth : Nat)
    (s : Assignment Nat) (tables : List (List (Nat × Nat))) : Bool :=
  let actual := completions s
  (probes.map Prod.fst).eraseDups.all (point s tables) &&
    tables.any (fun t => t.isPerm s.sample) &&
    tables.all (fun t => actual.any (fun u => t.isPerm u)) &&
    actual.all (fun t => tables.any (fun u => t.isPerm u)) &&
    match depth with
    | 0 => true
    | n + 1 => probes.all fun p =>
      let survivors := tables.filter (fun t => t.contains p)
      match s.pin p.1 p.2 with
      | none => survivors.isEmpty
      | some next => agrees probes n next survivors

/-- Check {name}`Assignment.fresh` at a nonzero offset. Try all histories of
up to three reads, including repeated pins, contradictory observations,
absent values and a slot on either side of the group. -/
private def checkGroup (rows : List Nat) : Bool :=
  let keys := List.range' 7 rows.length
  let tables := (permutationsOf rows).map fun values => keys.zip values
  let probes := (List.range' 6 (rows.length + 2)).flatMap fun k =>
    [0, 1, 2, 3].map fun v => (k, v)
  agrees probes 3 (Assignment.fresh 7 rows) tables

#guard checkGroup []
#guard checkGroup [1]
#guard checkGroup [1, 1, 2]
#guard checkGroup [1, 2, 3]

/-- Check that {name}`Assignment.pin` consumes each occurrence once for a
large unordered copy. No permutation search is needed to read the last
slot, repeat the read and then read the first slot. -/
private def largeCopy : Bool := Id.run do
  let s := Assignment.fresh 1 (List.range 1000)
  let some a := s.pin 1000 0 | return false
  let some b := a.pin 1000 0 | return false
  let some c := b.pin 1 999 | return false
  return c.slots.length == 998 && c.pool.length == 998 &&
    c.sample.length == 1000 && c.sample.contains (1000, 0) &&
    c.sample.contains (1, 999) && (c.pin 1000 1).isNone && (c.pin 2 0).isNone

#guard largeCopy

/-- Check {name}`Assignment.probe` and {name}`Assignment.pin`.
If only the first column was read, both matching values of the
second column remain possible. The duplicate still fills another slot. -/
private def partialRead : Bool :=
  let group := Assignment.fresh 1 [(1, 2), (1, 2), (1, 3), (2, 4)]
  let next := group.probe 2 (fun p => p.1 == 1)
  next.length == 2 &&
    next.all (fun s => (s.pin 2 (2, 4)).isNone && (s.pin 1 (1, 2)).isSome) &&
    next.any (fun s => (s.pin 2 (1, 2)).isSome && (s.pin 1 (1, 3)).isSome) &&
    next.any (fun s => (s.pin 2 (1, 3)).isSome && (s.pin 1 (1, 3)).isNone)

#guard partialRead

/-- Compare {name}`Assignment.edit` after {name}`Assignment.pin`
with the concrete image of every matching small table.
The saved image retains the observation, even if the edit rolls back. -/
private def checkEdit (key old : Nat) (value : Option Nat) : Bool :=
  let group := Assignment.fresh 1 [3, 5, 3]
  let saved := (completions group).filter fun rows => rows.contains (key, old)
  let changed := saved.map fun rows =>
    (value.map (key, ·)).toList ++ rows.erase (key, old)
  match group.pin key old, group.edit key old value with
  | none, none => saved.isEmpty
  | some original, some edited =>
    agrees [] 0 edited changed && agrees [] 0 original saved &&
      (original.pin key 9).isNone && (edited.pin key old).isNone
  | _, _ => false

#guard [0, 1, 2, 3, 4].all fun k =>
  [3, 5, 7].all fun a => checkEdit k a none && checkEdit k a (some 9)

end AssignmentExamples

namespace Belay.Sqlite.Model

/-- Check {name}`RowAssignment.witness` after observations arrive out of key
order. A later deletion must leave a hole without moving the pinned row. -/
private def physicalCopy : Bool := Id.run do
  let s : RowAssignment := Bags.Assignment.fresh 1 [[.integer 10], [.integer 20], [.integer 30], [.integer 20]]
  let some t := s.pin 2 [.integer 30] | return false
  let some u := t.pin 4 [.integer 10] | return false
  let some v := u.edit 1 [.integer 20] none | return false
  let entries := fun (group : RowAssignment) =>
    group.witness.map fun row => (row.rowid, row.values)
  return entries u == [(1, [.integer 20]), (2, [.integer 30]), (3, [.integer 20]), (4, [.integer 10])] &&
    entries v == [(2, [.integer 30]), (3, [.integer 20]), (4, [.integer 10])]

#guard physicalCopy

end Belay.Sqlite.Model
