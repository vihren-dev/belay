module

public import Belay.Sqlite.Model.Bags.Prefix

public section

set_option doc.verso true

/-! Find a different observable prefix to witness multiplicity without
enumerating permutations. -/

namespace Belay.Sqlite.Model.Bags.Ranked
variable {α : Type} [DecidableEq α]

/-- Search the visible groups of a sample. The suffix starts at the given
offset in the original sample. Skip empty and uniform groups. On finding
a different value, move one copy to the front of its tie group. -/
private def changeGroup (sample : List α) : Ranked α → List α → Nat → Nat → Option (List α)
  | [], _, _, _ => none
  | g :: gs, remaining, offset, n =>
    if n == 0 then none
    else
      let size := g.card
      let group := remaining.take size
      let rest := remaining.drop size
      let changed := group.head?.bind fun x => group.find? fun y => decide (y ≠ x)
      match changed with
      | none => changeGroup sample gs rest (offset + size) (n - size)
      | some y => some (sample.take offset ++ (y :: group.erase y) ++ rest)

/-- Given a full arrangement, return another full arrangement differing
in the first {lit}`n` rows, or none if that prefix is fixed. For example,
the sample {lit}`[1, 2, 2, 3]` in groups of sizes one and three can
become {lit}`[1, 3, 2, 2]` at a limit of two. Supply an arrangement
already admitted by the ranking. The search makes a constant number
of linear passes over the groups visited, with one final prefix copy. -/
def otherPrefix (r : Ranked α) (sample : List α) (n : Nat) : Option (List α) :=
  changeGroup sample r sample 0 n

end Belay.Sqlite.Model.Bags.Ranked
